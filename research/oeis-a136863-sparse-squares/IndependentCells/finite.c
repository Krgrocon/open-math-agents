/* Exhaust decimal exponent vectors up to the proved ceiling in Proof.md. */
#ifdef LEAN_CLANG_NO_CRT_HEADERS
extern int printf(const char *, ...);
extern void exit(int);
#else
#include <stdio.h>
#include <stdlib.h>
#endif

typedef unsigned long long Count;
enum { LIMIT = 400, MAX_TERMS = 6, SPACE = 2 * LIMIT + 8 };
static const int allowed[10] = {1, 1, 0, 0, 1, 0, 0, 1, 0, 0};
static const int digits[3] = {1, 4, 7};

static int ceiling, max_terms, position[MAX_TERMS], coefficient[MAX_TERMS];
static int leading_allowed[10][10];
static unsigned char square[MAX_TERMS + 1][SPACE];
static Count visited[MAX_TERMS + 1], solutions[MAX_TERMS + 1];

static void increment(Count *counter) {
    if (*counter == ~(Count)0) exit(3);
    ++*counter;
}

static void add_at(unsigned char *number, int index, int value) {
    while (value) {
        if (index >= SPACE) exit(3);
        value += number[index];
        number[index++] = (unsigned char)(value % 10);
        value /= 10;
    }
}

static void record_solution(int count) {
    increment(&solutions[count]);
    printf("{\"witness\":[");
    for (int i = 0; i < count; ++i) {
        printf("%s[%d,%d]", i ? "," : "", position[i], coefficient[i]);
    }
    printf("]}\n");
}

static void visit(int count, int first, int top) {
    increment(&visited[count]);
    int bad = first;
    while (bad <= top && allowed[square[count][bad]]) ++bad;
    if (bad > top) {
        record_solution(count);
        bad = ceiling;
    }
    if (count == max_terms) return;
    if (bad > ceiling) bad = ceiling;

    int last = position[count - 1];
    for (int e = last + 1; e <= bad; ++e) {
        int old_digit = e <= top ? square[count][e] : 0;
        int second_digit = e == last + 1 ? coefficient[count - 1] : 0;
        for (unsigned i = 0; i < 3; ++i) {
            int d = digits[i];
            if (!allowed[(old_digit + 2 * d * coefficient[0]) % 10]) continue;
            if (count + 1 == max_terms && !leading_allowed[d][second_digit]) continue;

            position[count] = e;
            coefficient[count] = d;
            unsigned char *next = square[count + 1];
            int next_top = 2 * e + 3;
            /* Positions below e are valid and cannot change again. */
            for (int j = e; j <= next_top; ++j) {
                next[j] = j <= top ? square[count][j] : 0;
            }
            for (int j = 0; j < count; ++j) {
                add_at(next, position[j] + e, 2 * coefficient[j] * d);
            }
            add_at(next, 2 * e, d * d);
            visit(count + 1, e, next_top);
        }
    }
}

static int read_nat(const char *s) {
    int n = 0;
    if (!*s) exit(1);
    while (*s) {
        if (*s < '0' || *s > '9' || n > LIMIT) exit(1);
        n = 10 * n + (*s++ - '0');
    }
    return n;
}

static void prepare_leading_digits(void) {
    for (int first = 1; first <= 9; ++first) {
        for (int second = 0; second <= 9; ++second) {
            int D = 10 * first + second;
            for (int prefix = D * D; prefix < (D + 1) * (D + 1); ++prefix) {
                int remainder = prefix;
                while (remainder && allowed[remainder % 10]) remainder /= 10;
                if (!remainder) {
                    leading_allowed[first][second] = 1;
                    break;
                }
            }
        }
    }
}

int main(int argc, char **argv) {
    if (argc != 3) return 1;
    max_terms = read_nat(argv[1]);
    ceiling = read_nat(argv[2]);
    if (max_terms < 1 || max_terms > MAX_TERMS || ceiling > LIMIT) return 1;
    prepare_leading_digits();
    /* Of the possible nonzero units digits, only 1 squares into the alphabet. */
    position[0] = 0;
    coefficient[0] = 1;
    square[1][0] = 1;
    visit(1, 0, 1);

    printf("{\"ceiling\":%d,\"visited\":[", ceiling);
    for (int i = 1; i <= max_terms; ++i) printf("%s%llu", i > 1 ? "," : "", visited[i]);
    printf("],\"solutions\":[");
    for (int i = 1; i <= max_terms; ++i) printf("%s%llu", i > 1 ? "," : "", solutions[i]);
    printf("]}\n");
    return 0;
}
