// Find a divisor for the squarefree tail verifier. The verifier checks every
// returned factor and supplies the primality proofs.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <gmpxx.h>
#include <iostream>
#include <utility>
#include <vector>

struct Point {
    mpz_class x;
    mpz_class z;
};

class Curve {
    const mpz_class& n;
    const mpz_class a24;

public:
    Curve(const mpz_class& modulus, const mpz_class& parameter) : n(modulus), a24(parameter) {}

    Point twice(const Point& p) const {
        const mpz_class sum = (p.x+p.z)%n;
        const mpz_class difference = (p.x-p.z)%n;
        const mpz_class u = (sum*sum)%n;
        const mpz_class v = (difference*difference)%n;
        const mpz_class delta = u-v;
        return {(u*v)%n, (delta*((v+a24*delta)%n))%n};
    }

    Point add(const Point& p, const Point& q, const Point& difference) const {
        const mpz_class u = ((p.x-p.z)*(q.x+q.z))%n;
        const mpz_class v = ((p.x+p.z)*(q.x-q.z))%n;
        const mpz_class sum = u+v;
        const mpz_class delta = u-v;
        return {(difference.z*((sum*sum)%n))%n, (difference.x*((delta*delta)%n))%n};
    }

    Point multiply(const Point& p, const mpz_class& k) const {
        if (k == 0) return {1,0};
        Point a = p;
        Point b = twice(p);
        for (auto i = mpz_sizeinbase(k.get_mpz_t(), 2)-1; i > 0; --i) {
            Point next = add(a,b,p);
            if (mpz_tstbit(k.get_mpz_t(), i-1)) {
                a = std::move(next);
                b = twice(b);
            } else {
                b = std::move(next);
                a = twice(a);
            }
        }
        return a;
    }
};

mpz_class gcd(const mpz_class& a, const mpz_class& b) {
    mpz_class result;
    mpz_gcd(result.get_mpz_t(), a.get_mpz_t(), b.get_mpz_t());
    return result;
}

bool proper(const mpz_class& n, const mpz_class& d) {
    return 1 < d && d < n;
}

mpz_class stage_two(const mpz_class& n, const Curve& curve, const Point& start,
                    const std::vector<int>& primes, int first_bound) {
    constexpr int stride = 210;
    constexpr int half = stride/2;
    const Point stride_point = curve.multiply(start,stride);
    std::array<Point, half+1> baby;
    for (int j = 1; j <= half; ++j) baby[j] = curve.multiply(start,j);
    auto p = std::upper_bound(primes.begin(), primes.end(), first_bound);
    int i = (*p+half)/stride;
    Point prior = curve.multiply(stride_point,i-1);
    Point current = curve.multiply(stride_point,i);
    std::vector<mpz_class> batch;
    mpz_class product = 1;
    for (; p != primes.end(); ++p) {
        const int center = (*p+half)/stride;
        while (i < center) {
            Point next = curve.add(current,stride_point,prior);
            prior = std::move(current);
            current = std::move(next);
            ++i;
        }
        const Point& small = baby[std::abs(*p-i*stride)];
        const mpz_class difference = (current.x*small.z-small.x*current.z)%n;
        product = (product*difference)%n;
        batch.push_back(difference);
        if (batch.size() >= 128 || p+1 == primes.end()) {
            const mpz_class d = gcd(product,n);
            if (proper(n,d)) return d;
            if (d == n) {
                for (const auto& value : batch) {
                    const mpz_class single = gcd(value,n);
                    if (proper(n,single)) return single;
                }
            }
            batch.clear();
            product = 1;
        }
    }
    return 1;
}

int main(int argc, char** argv) {
    if (argc != 5) return 2;
    const mpz_class n(argv[1]);
    const int first_bound = std::atoi(argv[2]);
    const int second_bound = std::atoi(argv[3]);
    const int curves = std::atoi(argv[4]);
    if (n <= 2 || first_bound < 420 || second_bound <= first_bound || second_bound > 10000000) return 2;
    std::vector<bool> sieve(second_bound+1,true);
    std::vector<int> primes;
    mpz_class scalar = 1;
    for (int p = 2; p <= second_bound; ++p) {
        if (!sieve[p]) continue;
        if (p <= second_bound/p) {
            for (int j = p*p; j <= second_bound; j += p) sieve[j] = false;
        }
        primes.push_back(p);
        if (p > first_bound) continue;
        int power = p;
        while (power <= first_bound/p) power *= p;
        scalar *= power;
    }
    const mpz_class two = 2;
    mpz_class residue;
    mpz_powm(residue.get_mpz_t(),two.get_mpz_t(),scalar.get_mpz_t(),n.get_mpz_t());
    const mpz_class pminus1 = gcd(residue-1,n);
    if (proper(n,pminus1)) {
        std::cout << pminus1 << '\n';
        return 0;
    }
    for (int offset = 0; offset < curves; ++offset) {
        const mpz_class seed = offset+6;
        const mpz_class u = (seed*seed-5)%n;
        const mpz_class v = (4*seed)%n;
        const mpz_class u3 = (u*u*u)%n;
        const mpz_class v3 = (v*v*v)%n;
        const mpz_class denominator = (16*u3*v)%n;
        mpz_class inverse;
        if (!mpz_invert(inverse.get_mpz_t(),denominator.get_mpz_t(),n.get_mpz_t())) {
            const mpz_class d = gcd(denominator,n);
            if (proper(n,d)) {
                std::cout << d << '\n';
                return 0;
            }
            continue;
        }
        const mpz_class w = v-u;
        Curve curve(n, (w*w*w*(3*u+v)*inverse)%n);
        const Point point = curve.multiply({u3,v3}, scalar);
        mpz_class d = gcd(point.z,n);
        if (d == 1 && primes.back() > first_bound) d = stage_two(n,curve,point,primes,first_bound);
        if (proper(n,d)) {
            std::cout << d << '\n';
            return 0;
        }
    }
    return 1;
}
