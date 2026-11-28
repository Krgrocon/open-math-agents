/* Generate a witness tape. The independent decoder validates every code. */
#if defined(_WIN32)
#define EXPORT __declspec(dllexport)
#else
#define EXPORT
#endif

typedef struct {
    int center;
    int edge;
    int code;
} Choice;

static void offer(Choice best[2], int center, int edge, int code) {
    Choice trial = {center, edge, code};
    if (center == best[0].center) {
        if (edge > best[0].edge) best[0] = trial;
    } else if (edge > best[0].edge) {
        best[1] = best[0];
        best[0] = trial;
    } else if (edge > best[1].edge) {
        best[1] = trial;
    }
}

EXPORT int cover_component(int depth, int x, int stop, int count, const int *rows,
                           unsigned char *out, int capacity) {
    int used = 0;
    while (x < stop) {
        Choice best[2] = {{-1000000000, x, -1}, {-1000000001, x, -1}};
        for (int i = 0; i < count; ++i) {
            const int step = rows[3*i], left = rows[3*i+1], right = rows[3*i+2];
            const int dist = x-left;
            const int quotient = dist < 0 ? -((-dist+step-1)/step) : dist/step;
            for (int j = 0; j < depth; ++j) {
                const int center = step*(quotient-j);
                if (center+right > x) offer(best, center, center+right, 2*i+j);
            }
        }
        if (best[depth-1].code < 0) return -1;
        if (used+depth > capacity) return -2;
        for (int j = 0; j < depth; ++j) out[used++] = (unsigned char) best[j].code;
        x = best[depth-1].edge < stop ? best[depth-1].edge : stop;
    }
    return used;
}
