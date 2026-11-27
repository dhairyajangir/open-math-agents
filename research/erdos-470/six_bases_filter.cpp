// Outward-rounded integer interval filter for the excess-630 search.
// Send every cell the filter cannot exclude to the exact verifier.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <gmpxx.h>
#include <iostream>
#include <numeric>
#include <sstream>
#include <string>
#include <vector>

using Wide = __uint128_t;
using Word = unsigned long;
static_assert(sizeof(Word) == 8);
constexpr Word A = 32656;
constexpr Word B = 32865;
constexpr Word C = 105;
constexpr int precision = 48;
constexpr Word unit = Word{1} << precision;
constexpr int maximum_cached_prime = 1000000;
constexpr int exponent_limit = 4;
#ifndef EXCESS_MAX_BASES
#define EXCESS_MAX_BASES 7
#endif
constexpr int maximum_bases = EXCESS_MAX_BASES;
static_assert(7 <= maximum_bases && maximum_bases <= 15);
int base_count = 6;
Word exact_offset = C;
using Floors = std::array<int, maximum_bases>;
using ExactBases = std::array<mpz_class, maximum_bases>;

constexpr Wide power(Wide p, int e) {
    Wide result = 1;
    for (int i = 0; i < e; ++i) result *= p;
    return result;
}

constexpr Wide first_four_num = Wide{631}*641*643*647;
constexpr Wide first_four_den = Wide{630}*640*642*646;
static_assert(A*first_four_num < B*first_four_den);
static_assert(A*first_four_num*power(15490, 2) <= B*first_four_den*power(15489, 2));
static_assert(A*first_four_num*power(23235, 3) <= B*first_four_den*power(23234, 3));
static_assert(A*power(1000, 6) <= B*power(999, 6));
static_assert(A*power(1098, 7) <= B*power(1097, 7));
static_assert(power(631, 6) > Wide{C}*unit);

Floors initial_floors() {
    Floors floors;
    floors.fill(1);
    return floors;
}

struct Bounds {
    Word lower;
    Word upper;
};

struct PrimeFactors {
    std::array<Bounds, exponent_limit> by_exponent;
    Bounds limit;
};

std::vector<int> primes;
std::vector<PrimeFactors> factors;
std::array<Word, maximum_bases> support;
std::array<const PrimeFactors*, maximum_bases> support_factors;
std::ofstream deferred;
Word prefixes = 0;
Word deferred_prefixes = 0;
Word candidate_supports = 0;
Word deferred_supports = 0;

void defer(char kind, int length) {
    deferred << kind;
    for (int i = 0; i < length; ++i) deferred << ' ' << support[i];
    deferred << '\n';
}

bool needs_exact_check(Floors& floors, unsigned free) {
    if (*std::max_element(floors.begin(), floors.end()) > exponent_limit) return true;
    Word lower = unit;
    Word upper = unit;
    int next = -1;
    for (int i = 0; i < base_count; ++i) {
        const auto& data = *support_factors[i];
        const Bounds at_floor = data.by_exponent[floors[i] - 1];
        lower = static_cast<Word>((Wide{lower} * at_floor.lower) >> precision);
        if ((free & (1u << i)) != 0) {
            upper = static_cast<Word>((Wide{upper} * data.limit.upper + unit - 1) >> precision);
            if (next < 0 || floors[i] < floors[next]) next = i;
        } else {
            upper = static_cast<Word>((Wide{upper} * at_floor.upper + unit - 1) >> precision);
        }
    }
    // For six bases >=631, C*unit/t is strictly less than 1.
    if (Wide{A} * lower > Wide{B} * unit + 1 || Wide{A} * upper <= Wide{B} * unit) return false;
    if (next < 0 || floors[next] == exponent_limit) return true;
    if (needs_exact_check(floors, free & ~(1u << next))) return true;
    ++floors[next];
    const bool unresolved = needs_exact_check(floors, free);
    --floors[next];
    return unresolved;
}

bool two_tails_possible(Wide numerator, Wide denominator, int p) {
    return A * numerator * p * p > B * denominator * (p - 1) * (p - 1);
}

void filter_suffix(int index, Wide m, Wide sigma, Wide numerator, Wide denominator) {
    ++prefixes;
    const int last_index = base_count-1;
    const Wide deficit = B * m - A * sigma;
    const Wide lower = std::max(Wide{support[last_index-1]+1}, (A * sigma - C + deficit - 1) / deficit);
    if (B * denominator <= A * numerator) {
        defer('P', last_index);
        ++deferred_prefixes;
        return;
    }
    const Wide upper = (B * denominator - 1) / (B * denominator - A * numerator);
    if (upper < lower) return;
    if (upper > maximum_cached_prime || upper - lower > 4096) {
        defer('P', last_index);
        ++deferred_prefixes;
        return;
    }
    auto first = std::lower_bound(primes.begin() + index, primes.end(), static_cast<int>(lower));
    auto last = std::upper_bound(first, primes.end(), static_cast<int>(upper));
    candidate_supports += last - first;
    for (; first != last; ++first) {
        support[last_index] = *first;
        support_factors[last_index] = &factors[first - primes.begin()];
        auto floors = initial_floors();
        if (needs_exact_check(floors, (1u << base_count) - 1)) {
            defer('S', base_count);
            ++deferred_supports;
        }
    }
}

void search_prefix(int depth, int start, Wide m, Wide sigma, Wide numerator, Wide denominator) {
    if (depth == 4) {
        const Wide floor_p = A * sigma / (B * m - A * sigma);
        const auto first = std::upper_bound(primes.begin() + start, primes.end(), floor_p);
        for (auto it = first; it != primes.end(); ++it) {
            const int p = *it;
            if (!two_tails_possible(numerator, denominator, p)) break;
            support[4] = p;
            support_factors[4] = &factors[it - primes.begin()];
            filter_suffix(static_cast<int>(it - primes.begin()) + 1, m*p, sigma*(p+1),
                          numerator*p, denominator*(p-1));
        }
        return;
    }
    for (int i = start; i + 4 - depth < static_cast<int>(primes.size()); ++i) {
        Wide un = numerator;
        Wide ud = denominator;
        for (int j = i; j < i + 4 - depth; ++j) {
            un *= primes[j];
            ud *= primes[j] - 1;
        }
        if (!two_tails_possible(un, ud, primes[i + 4 - depth])) break;
        const int p = primes[i];
        support[depth] = p;
        support_factors[depth] = &factors[i];
        search_prefix(depth + 1, i + 1, m*p, sigma*(p+1), numerator*p, denominator*(p-1));
    }
}

void search_seven_prefix(int depth, int start, Wide m, Wide sigma, Wide numerator,
                         Wide denominator, int last_prefix_prime) {
    const int missing = 6-depth;
    for (int i = start; i+missing <= static_cast<int>(primes.size()); ++i) {
        const int p6 = primes[i+missing-1];
        if (p6 > last_prefix_prime) break;
        Wide un = numerator;
        Wide ud = denominator;
        for (int j = i; j < i+missing-1; ++j) {
            un *= primes[j];
            ud *= primes[j]-1;
        }
        if (!two_tails_possible(un, ud, p6)) break;
        const int p = primes[i];
        const Wide next_m = m*p;
        const Wide next_sigma = sigma*(p+1);
        if (A*next_sigma >= B*next_m) continue;
        support[depth] = p;
        support_factors[depth] = &factors[i];
        if (missing == 1) {
            filter_suffix(i+1, next_m, next_sigma, numerator*p, denominator*(p-1));
        } else {
            search_seven_prefix(depth+1, i+1, next_m, next_sigma, numerator*p,
                                denominator*(p-1), last_prefix_prime);
        }
    }
}

bool squarefree_completion = false;

void squarefree_suffix(int start, Wide m, Wide sigma, bool replay = false) {
    ++prefixes;
    const Wide s = A*sigma;
    const Wide d = B*m-s;
    const Wide lower = std::max(Wide{support[4]+1}, s/d+1);
    // If p >= 2S/D+1, then Dp²-S(2p+1)+C > 0, excluding q > p.
    const Wide upper = 2*s/d+1;
    if (upper < lower) return;
    if (upper > static_cast<Word>(primes.back()) || (!replay && upper-lower > 8192)) {
        defer('P', 5);
        ++deferred_prefixes;
        return;
    }
    auto p = std::lower_bound(primes.begin()+start, primes.end(), static_cast<int>(lower));
    const auto end = std::upper_bound(p, primes.end(), static_cast<int>(upper));
    for (; p != end; ++p) {
        const Wide denominator = d*(*p)-s;
        const Wide numerator = s*(*p+1)-C;
        if (numerator <= denominator*(*p)) break;
        ++candidate_supports;
        if (numerator % denominator != 0) continue;
        const Wide q = numerator / denominator;
        mpz_class q_exact = static_cast<Word>(q >> 64);
        q_exact <<= 64;
        q_exact += static_cast<Word>(q);
        if (mpz_probab_prime_p(q_exact.get_mpz_t(), 25) == 0) continue;
        std::cout << "POTENTIAL WITNESS";
        for (int j = 0; j < 5; ++j) std::cout << ' ' << support[j];
        std::cout << ' ' << *p << ' ' << q_exact << '\n' << std::flush;
        squarefree_completion = true;
        return;
    }
}

int replay_squarefree(const char* path) {
    std::ifstream input(path);
    if (!input) return 2;
    for (std::string line; std::getline(input, line);) {
        std::istringstream cell(line);
        char kind;
        if (!(cell >> kind) || kind != 'P') return 2;
        Wide m = 1;
        Wide sigma = 1;
        for (int i = 0; i < 5; ++i) {
            if (!(cell >> support[i])) return 2;
            if (support[i] > 23234 || (i > 0 && support[i-1] >= support[i]) ||
                !std::binary_search(primes.begin(), primes.end(), support[i])) return 2;
            m *= support[i];
            sigma *= support[i]+1;
        }
        if (A*sigma >= B*m) return 2;
        const auto start = std::upper_bound(primes.begin(), primes.end(), support[4])-primes.begin();
        squarefree_suffix(static_cast<int>(start), m, sigma, true);
        if (squarefree_completion) return 0;
        if (prefixes % 100000 == 0) {
            std::cout << prefixes << " candidates=" << candidate_supports
                      << " deferred_prefixes=" << deferred_prefixes << '\n' << std::flush;
        }
    }
    std::cout << "FINISHED " << prefixes << " candidates=" << candidate_supports
              << " deferred_prefixes=" << deferred_prefixes << '\n';
    return !input.eof() || !deferred;
}

void search_squarefree_prefix(int depth, int start, Wide m, Wide sigma) {
    const int missing = 5-depth;
    for (int i = start; i+missing <= static_cast<int>(primes.size()); ++i) {
        if (primes[i+missing-1] > 23234) break;
        Wide next_m = m;
        Wide next_sigma = sigma;
        for (int j = i; j < i+missing; ++j) {
            next_m *= primes[j];
            next_sigma *= primes[j]+1;
        }
        const Wide p5 = primes[i+missing-1];
        if (A*next_sigma*(p5+1)*(p5+1) <= B*next_m*p5*p5) break;
        const int p = primes[i];
        if (A*sigma*(p+1) >= B*m*p) continue;
        support[depth] = p;
        if (missing == 1) squarefree_suffix(i+1, next_m, next_sigma);
        else search_squarefree_prefix(depth+1, i+1, m*p, sigma*(p+1));
        if (squarefree_completion) return;
    }
}

PrimeFactors make_factors(Word p) {
    PrimeFactors data;
    data.limit = {unit + unit/(p-1), unit + unit/(p-1) + 1};
    Word partial = unit;
    Word term = unit;
    for (int i = 0; i < exponent_limit; ++i) {
        term /= p;
        partial += term;
        data.by_exponent[i] = {partial, partial + static_cast<Word>(i + 1)};
    }
    return data;
}

void initialize_primes(int limit, bool need_factors) {
    std::vector<bool> prime(limit + 1, true);
    for (int p = 2; p*p <= limit; ++p) {
        if (!prime[p]) continue;
        for (int d = p*p; d <= limit; d += p) prime[d] = false;
    }
    for (int p = 631; p <= limit; ++p) {
        if (!prime[p]) continue;
        primes.push_back(p);
        if (need_factors) factors.push_back(make_factors(p));
    }
}

Word prefix_boxes = 0;
Word deferred_large_windows = 0;

struct ExactPower {
    mpz_class power;
    mpz_class sigma;
};

struct PowerTable {
    std::array<std::vector<ExactPower>, maximum_bases> powers;
    std::array<int, maximum_bases> computed{};

    void reset() { computed.fill(0); }

    template <typename Prime>
    const ExactPower& at(const Prime& p, int i, int exponent) {
        auto& list = powers[i];
        if (static_cast<std::size_t>(exponent) >= list.size()) list.resize(exponent+1);
        if (computed[i] == 0) list[0] = {1, 1};
        while (computed[i] < exponent) {
            const int past = computed[i]++;
            list[past+1].power = p*list[past].power;
            list[past+1].sigma = list[past].sigma+list[past+1].power;
        }
        return list[exponent];
    }
};

void filter_narrow_support(Word q, const PrimeFactors& data, Floors& floors,
                           unsigned free) {
    ++candidate_supports;
    const int last_index = base_count-1;
    support[last_index] = q;
    support_factors[last_index] = &data;
    if (needs_exact_check(floors, free | (1u << last_index))) {
        deferred << 'S';
        for (int i = 0; i < base_count; ++i) deferred << ' ' << support[i];
        for (int i = 0; i < base_count; ++i) deferred << ' ' << floors[i];
        deferred << ' ' << free << '\n';
        ++deferred_supports;
    }
}

void narrow_prefix(PowerTable& powers, Floors& floors, unsigned free) {
    ++prefix_boxes;
    mpz_class m = 1;
    mpz_class sigma = 1;
    mpz_class top_num = A;
    mpz_class top_den = 1;
    int next = -1;
    const int last_index = base_count-1;
    for (int i = 0; i < last_index; ++i) {
        const Word p = support[i];
        const auto& [n, s] = powers.at(p, i, floors[i]);
        m *= n;
        sigma *= s;
        if (free & (1u << i)) {
            top_num *= p;
            top_den *= p-1;
            if (next < 0 || floors[i] < floors[next]) next = i;
        } else {
            top_num *= s;
            top_den *= n;
        }
    }
    const mpz_class deficit = B*m-A*sigma;
    if (deficit <= 0) return;
    const mpz_class numerator = A*sigma-C;
    const mpz_class endpoint = (numerator+deficit-1)/deficit;
    const mpz_class lower = std::max(mpz_class(support[last_index-1]+1), endpoint);
    const mpz_class limit_deficit = B*top_den-top_num;
    if (limit_deficit > 0) {
        const mpz_class upper = (B*top_den-1)/limit_deficit;
        if (upper < lower) return;
        if (upper-lower <= 320) {
            if (upper <= maximum_cached_prime) {
                const auto first = std::lower_bound(primes.begin(), primes.end(), lower.get_ui());
                const auto last = std::upper_bound(first, primes.end(), upper.get_ui());
                for (auto it = first; it != last; ++it) {
                    filter_narrow_support(*it, factors[it-primes.begin()], floors, free);
                }
            } else if (mpz_fits_ulong_p(upper.get_mpz_t())) {
                mpz_class q = lower;
                if (mpz_even_p(q.get_mpz_t())) ++q;
                for (; q <= upper; q += 2) {
                    if (mpz_probab_prime_p(q.get_mpz_t(), 16) != 0) {
                        filter_narrow_support(q.get_ui(), make_factors(q.get_ui()), floors, free);
                    }
                }
            } else {
                deferred << 'Q';
                for (int i = 0; i < last_index; ++i) deferred << ' ' << support[i];
                for (int i = 0; i < last_index; ++i) deferred << ' ' << floors[i];
                deferred << ' ' << free << ' ' << lower << ' ' << upper << '\n';
                ++deferred_large_windows;
            }
            return;
        }
    }
    if (next < 0) {
        std::cerr << "Could not bound a fixed deficient prefix\n";
        std::exit(1);
    }
    narrow_prefix(powers, floors, free & ~(1u << next));
    ++floors[next];
    narrow_prefix(powers, floors, free);
    --floors[next];
}

int replay_prefixes(const char* path) {
    std::ifstream input(path);
    if (!input) return 2;
    PowerTable powers;
    for (std::string line; std::getline(input, line);) {
        std::istringstream cell(line);
        char kind;
        if (!(cell >> kind)) return 2;
        if (kind == 'S') {
            deferred << line << '\n';
            continue;
        }
        if (kind != 'P') return 2;
        const int last_index = base_count-1;
        for (int i = 0; i < last_index; ++i) {
            if (!(cell >> support[i])) return 2;
            if (i > 0 && support[i-1] >= support[i]) return 2;
            const auto p = std::lower_bound(primes.begin(), primes.end(), support[i]);
            if (p == primes.end() || static_cast<Word>(*p) != support[i]) return 2;
            support_factors[i] = &factors[p-primes.begin()];
        }
        auto floors = initial_floors();
        powers.reset();
        narrow_prefix(powers, floors, (1u << last_index)-1);
        ++prefixes;
        if (prefixes % 10000 == 0) {
            std::cout << prefixes << " prefix_boxes=" << prefix_boxes
                      << " candidates=" << candidate_supports << " deferred_supports="
                      << deferred_supports << " deferred_large_windows=" << deferred_large_windows
                      << '\n' << std::flush;
        }
    }
    std::cout << "FINISHED " << prefixes << " prefix_boxes=" << prefix_boxes
              << " candidates=" << candidate_supports << " deferred_supports=" << deferred_supports
              << " deferred_large_windows=" << deferred_large_windows << '\n';
    return !input.eof() || !deferred;
}

Word exact_boxes = 0;

template <unsigned Prime, unsigned Generator>
constexpr std::array<unsigned, Prime> log_table() {
    std::array<unsigned, Prime> logs{};
    unsigned p = 1;
    for (unsigned e = 0; e < Prime-1; ++e) {
        logs[p] = e;
        p = p*Generator % Prime;
    }
    return logs;
}

static constexpr auto logs13 = log_table<13, 2>();
static constexpr auto logs157 = log_table<157, 5>();
static_assert(A == 16*13*157 && std::gcd(A,B) == 1);
static_assert((B*32343+105) % A == 0 && (B*467+365) % A == 0);

struct ExactSearch {
    PowerTable powers;
    std::array<unsigned, maximum_bases> residues16{};
    std::array<unsigned, maximum_bases> exponents13{};
    std::array<unsigned, maximum_bases> exponents157{};
    std::array<unsigned, 1u << maximum_bases> free16{};
    unsigned target16;
    unsigned target13;
    unsigned target157;

    void reset(const ExactBases& bases) {
        const Word residue = exact_offset == 105 ? 32343 : 467;
        target16 = residue % 16;
        target13 = logs13[residue % 13];
        target157 = logs157[residue % 157];
        powers.reset();
        free16.fill(0);
        free16[0] = 1u << 1;
        for (int i = 0; i < base_count; ++i) {
            residues16[i] = mpz_fdiv_ui(bases[i].get_mpz_t(),16);
            exponents13[i] = logs13[mpz_fdiv_ui(bases[i].get_mpz_t(),13)];
            exponents157[i] = logs157[mpz_fdiv_ui(bases[i].get_mpz_t(),157)];
        }
    }

    unsigned subgroup16(unsigned free) {
        if (free16[free] != 0) return free16[free];
        const int i = __builtin_ctz(free);
        const unsigned subgroup = subgroup16(free & (free-1));
        unsigned enlarged = subgroup;
        unsigned q = residues16[i];
        while (q != 1) {
            for (unsigned s = subgroup; s != 0; s &= s-1) {
                enlarged |= 1u << ((q*__builtin_ctz(s)) % 16);
            }
            q = q*residues16[i] % 16;
        }
        return free16[free] = enlarged;
    }

    bool congruence_possible(const Floors& floors, unsigned free) {
        // The equation fixes the product modulo 32656. Free exponents contribute
        // elements of the subgroup generated by their prime residues.
        unsigned fixed16 = 1;
        unsigned fixed13 = 0;
        unsigned fixed157 = 0;
        unsigned divisor13 = 12;
        unsigned divisor157 = 156;
        for (int i = 0; i < base_count; ++i) {
            if (free & (1u << i)) {
                divisor13 = std::gcd(divisor13, exponents13[i]);
                divisor157 = std::gcd(divisor157, exponents157[i]);
            } else {
                unsigned q = residues16[i];
                if (floors[i] & 1) fixed16 *= q;
                if (floors[i] & 2) fixed16 *= q*q;
                fixed16 %= 16;
                fixed13 += (floors[i] % 12)*exponents13[i];
                fixed157 += (floors[i] % 156)*exponents157[i];
            }
        }
        if ((fixed13+12-target13) % divisor13 ||
            (fixed157+156-target157) % divisor157) return false;
        const unsigned required16 = target16*fixed16*fixed16*fixed16 % 16;
        return subgroup16(free) & (1u << required16);
    }
};

bool exact_support(ExactSearch& search, const ExactBases& bases, Floors& floors, unsigned free) {
    ++exact_boxes;
    if (!search.congruence_possible(floors, free)) return false;
    mpz_class m = 1;
    mpz_class sigma = 1;
    mpz_class min_num = 1;
    mpz_class min_den = 1;
    mpz_class top_num = A;
    mpz_class top_den = 1;
    int next = -1;
    int free_count = 0;
    for (int i = 0; i < base_count; ++i) {
        const auto& p = bases[i];
        const auto& [n, s] = search.powers.at(p, i, floors[i]);
        if (free & (1u << i)) {
            ++free_count;
            min_num *= s;
            min_den *= n;
            top_num *= p;
            top_den *= p-1;
            if (next < 0 || floors[i] < floors[next]) next = i;
        } else {
            m *= n;
            sigma *= s;
        }
    }
    if (free_count == 1) {
        const auto& p = bases[next];
        const mpz_class numerator = A*sigma+exact_offset*(p-1);
        const mpz_class denominator = A*sigma*p-B*m*(p-1);
        if (denominator <= 0 || !mpz_divisible_p(numerator.get_mpz_t(), denominator.get_mpz_t())) {
            return false;
        }
        const mpz_class power = numerator/denominator;
        mpz_class residue;
        const auto exponent = mpz_remove(residue.get_mpz_t(), power.get_mpz_t(), p.get_mpz_t());
        if (residue != 1 || exponent < static_cast<unsigned long>(floors[next])) return false;
        floors[next] = static_cast<int>(exponent);
        return true;
    }
    const mpz_class minimum = A*sigma*min_num-B*m*min_den;
    if (minimum == exact_offset) return true;
    if (minimum > exact_offset || free_count == 0 || sigma*top_num <= B*m*top_den) return false;
    if (exact_support(search, bases, floors, free & ~(1u << next))) return true;
    ++floors[next];
    if (exact_support(search, bases, floors, free)) return true;
    --floors[next];
    return false;
}

bool check_exact_support(ExactSearch& search, const ExactBases& bases, Floors floors, unsigned free) {
    search.reset(bases);
    if (!exact_support(search, bases, floors, free)) return false;
    mpz_class n = 98595;
    std::cout << "POTENTIAL WITNESS";
    for (int i = 0; i < base_count; ++i) {
        std::cout << ' ' << bases[i] << '^' << floors[i];
        mpz_class power;
        mpz_pow_ui(power.get_mpz_t(), bases[i].get_mpz_t(), floors[i]);
        n *= power;
    }
    std::cout << " yields " << n << '\n';
    return true;
}

int replay_supports(const char* path) {
    std::ifstream input(path);
    if (!input) return 2;
    Word supports = 0;
    Word windows = 0;
    ExactSearch search;
    ExactBases bases;
    for (std::string line; std::getline(input, line);) {
        std::istringstream cell(line);
        char kind;
        if (!(cell >> kind)) return 2;
        auto floors = initial_floors();
        const int last_index = base_count-1;
        unsigned free = (1u << last_index)-1;
        const int length = kind == 'Q' ? last_index : base_count;
        for (int i = 0; i < length; ++i) {
            if (!(cell >> bases[i])) return 2;
            if (bases[i] < 631 || (i > 0 && bases[i-1] >= bases[i]) ||
                mpz_even_p(bases[i].get_mpz_t()) ||
                mpz_divisible_ui_p(bases[i].get_mpz_t(),13) ||
                mpz_divisible_ui_p(bases[i].get_mpz_t(),157)) return 2;
        }
        if (kind == 'Q' || cell.peek() != std::char_traits<char>::eof()) {
            for (int i = 0; i < length; ++i) {
                if (!(cell >> floors[i]) || floors[i] < 1) return 2;
            }
            if (!(cell >> free) || (free >> last_index) != 0) return 2;
        }
        if (kind == 'S') {
            if (check_exact_support(search, bases, floors, free | (1u << last_index))) return 0;
            ++supports;
        } else if (kind == 'Q') {
            mpz_class q, upper;
            if (!(cell >> q >> upper) || q <= bases[last_index-1] || upper < q) return 2;
            if (mpz_even_p(q.get_mpz_t())) ++q;
            for (; q <= upper; q += 2) {
                if (mpz_probab_prime_p(q.get_mpz_t(), 16) == 0) continue;
                bases[last_index] = q;
                if (check_exact_support(search, bases, floors, free | (1u << last_index))) return 0;
            }
            ++windows;
        } else {
            return 2;
        }
        if ((supports+windows) % 100000 == 0) {
            std::cout << "supports=" << supports << " windows=" << windows << " exact_boxes="
                      << exact_boxes << '\n' << std::flush;
        }
    }
    std::cout << "EXHAUSTED supports=" << supports << " windows=" << windows << " exact_boxes="
              << exact_boxes << '\n';
    return !input.eof();
}

int main(int argc, char** argv) {
    const std::string mode = argc >= 2 ? argv[1] : "";
    if (argc == 5 && mode == "--exact-count") {
        base_count = std::atoi(argv[2]);
        exact_offset = std::strtoul(argv[3],nullptr,10);
        if (base_count < 1 || base_count > maximum_bases ||
            (exact_offset != 105 && exact_offset != 365)) return 2;
        return replay_supports(argv[4]);
    }
    if (mode == "--seven" || mode == "--seven-exact" || mode == "--seven-replay") base_count = 7;
    if (argc == 3 && std::string(argv[1]) == "--exact") return replay_supports(argv[2]);
    if (argc == 3 && mode == "--seven-exact") return replay_supports(argv[2]);
    const bool seven_search = argc == 5 && mode == "--seven";
    const bool squarefree_search = argc == 5 && mode == "--seven-squarefree";
    const bool flagged_search = seven_search || squarefree_search;
    if (argc != 4 && !flagged_search) {
        std::cerr << "Usage: six_bases_filter min_smallest max_smallest deferred_file\n"
                  << "   or: six_bases_filter --replay input_file deferred_file\n"
                  << "   or: six_bases_filter --exact input_file\n"
                  << "   or: six_bases_filter --exact-count count offset input_file\n"
                  << "Add --seven before the prime interval for seven bases.\n"
                  << "Use --seven-replay and --seven-exact for those records.\n"
                  << "Use --seven-squarefree for a squarefree-only search\n"
                  << "and --squarefree-replay for its deferred prefixes.\n";
        return 2;
    }
    deferred.open(argv[flagged_search ? 4 : 3]);
    if (!deferred) return 2;
    const bool squarefree_replay = mode == "--squarefree-replay";
    initialize_primes(squarefree_replay ? 10000000 : maximum_cached_prime,
                      !squarefree_search && !squarefree_replay);
    if (mode == "--replay" || mode == "--seven-replay") return replay_prefixes(argv[2]);
    if (squarefree_replay) return replay_squarefree(argv[2]);
    const int lo = std::atoi(argv[flagged_search ? 2 : 1]);
    const int hi = std::atoi(argv[flagged_search ? 3 : 2]);
    if (lo < 631 || hi < lo) return 2;
    int last_prefix_prime = 0;
    if (seven_search) {
        if (lo >= 1098) return 0;
        Wide numerator = 1;
        Wide denominator = 1;
        const auto smallest = std::lower_bound(primes.begin(),primes.end(),lo);
        for (int j = 0; j < 5; ++j) {
            const int p = smallest[j];
            numerator *= p;
            denominator *= p-1;
        }
        // An upper bound on the first five indices leaves a uniform bound on
        // prime six. The cap also bounds all products below 2^128.
        int lower = lo;
        int upper = 100000;
        if (two_tails_possible(numerator, denominator, upper)) {
            std::cerr << "This shard needs a smaller bound for its sixth prime\n";
            return 2;
        }
        while (lower+1 < upper) {
            const int mid = lower+(upper-lower)/2;
            if (two_tails_possible(numerator, denominator, mid)) lower = mid;
            else upper = mid;
        }
        last_prefix_prime = lower;
    }
    for (auto i = std::lower_bound(primes.begin(), primes.end(), lo); i != primes.end() && *i <= hi; ++i) {
        const int p = *i;
        if (flagged_search && p >= 1098) break;
        if (!flagged_search && p >= 1000) break;
        support[0] = p;
        if (!squarefree_search) support_factors[0] = &factors[i-primes.begin()];
        const int start = static_cast<int>(i-primes.begin())+1;
        if (seven_search) search_seven_prefix(1, start, p, p+1, p, p-1, last_prefix_prime);
        else if (squarefree_search) search_squarefree_prefix(1, start, p, p+1);
        else search_prefix(1, start, p, p+1, p, p-1);
        std::cout << p << " prefixes=" << prefixes << " candidates=" << candidate_supports
                  << " deferred_prefixes=" << deferred_prefixes << " deferred_supports=" << deferred_supports
                  << '\n' << std::flush;
        if (squarefree_completion) break;
    }
    return !deferred;
}
