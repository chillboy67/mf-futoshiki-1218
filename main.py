import os
import sys
sys.setrecursionlimit(10000)

PEERS = {}


def peers_for(n):
    p = PEERS.get(n)
    if p is None:
        p = []
        for r in range(n):
            for c in range(n):
                s = [r * n + cc for cc in range(n) if cc != c]
                s += [rr * n + c for rr in range(n) if rr != r]
                p.append(tuple(s))
        PEERS[n] = p
    return p


def solve(n, givens, ineqs):
    """givens: list of n*n ints (0 empty). ineqs: list of (a, b) with a < b.
    Returns list of n*n values."""
    nn = n * n
    full = (1 << (n + 1)) - 2  # bits 1..n
    dom = [full] * nn
    for i, v in enumerate(givens):
        if v:
            dom[i] = 1 << v
    less = [[] for _ in range(nn)]     # less[a] = cells that must exceed a
    greater = [[] for _ in range(nn)]  # greater[b] = cells that must be below b
    for a, b in ineqs:
        less[a].append(b)
        greater[b].append(a)
    # Inequality chain bounds: a cell below a chain of length L is >= L+1,
    # a cell above a chain of length L is <= n-L.
    lo = [1] * nn
    hi = [n] * nn
    for _ in range(n):
        changed = False
        for a, b in ineqs:
            if lo[b] < lo[a] + 1:
                lo[b] = lo[a] + 1
                changed = True
            if hi[a] > hi[b] - 1:
                hi[a] = hi[b] - 1
                changed = True
        if not changed:
            break
    for i in range(nn):
        if not givens[i]:
            dom[i] = ((1 << (hi[i] + 1)) - 1) & ~((1 << lo[i]) - 1)
    peers = peers_for(n)
    units = [[r * n + c for c in range(n)] for r in range(n)] + \
            [[r * n + c for r in range(n)] for c in range(n)]
    degree = [len(less[i]) + len(greater[i]) for i in range(nn)]

    def propagate(dom, stack):
        inq = bytearray(nn)
        for i in stack:
            inq[i] = 1
        while stack:
            i = stack.pop()
            inq[i] = 0
            d = dom[i]
            if d == 0:
                return False
            if d & (d - 1) == 0:
                nd_bit = ~d
                for p in peers[i]:
                    pd = dom[p]
                    if pd & d:
                        pd &= nd_bit
                        if pd == 0:
                            return False
                        dom[p] = pd
                        if not inq[p]:
                            inq[p] = 1
                            stack.append(p)
            # i < j: i below max(j), j above min(i)
            for j in less[i]:
                dj = dom[j]
                nd = d & ((1 << (dj.bit_length() - 1)) - 1)
                if nd != d:
                    if nd == 0:
                        return False
                    d = nd
                    dom[i] = nd
                mini = (d & -d).bit_length() - 1
                ndj = dj & ~((1 << (mini + 1)) - 1)
                if ndj != dj:
                    if ndj == 0:
                        return False
                    dom[j] = ndj
                    if not inq[j]:
                        inq[j] = 1
                        stack.append(j)
            # j < i: i above min(j), j below max(i)
            for j in greater[i]:
                dj = dom[j]
                minj = (dj & -dj).bit_length() - 1
                nd = d & ~((1 << (minj + 1)) - 1)
                if nd != d:
                    if nd == 0:
                        return False
                    d = nd
                    dom[i] = nd
                maxi = d.bit_length() - 1
                ndj = dj & ((1 << maxi) - 1)
                if ndj != dj:
                    if ndj == 0:
                        return False
                    dom[j] = ndj
                    if not inq[j]:
                        inq[j] = 1
                        stack.append(j)
        return True

    def search(dom):
        # Hidden singles only when no binary cell is waiting to branch on:
        # they cost a full unit scan but collapse hard searches.
        min_cnt = 99
        for d in dom:
            if d & (d - 1):
                c = d.bit_count()
                if c < min_cnt:
                    min_cnt = c
                    if c == 2:
                        break
        while min_cnt > 2:
            assign = []
            for unit in units:
                once = 0
                twice = 0
                for i in unit:
                    d = dom[i]
                    twice |= once & d
                    once |= d
                if once != full:
                    return None
                hidden = once & ~twice
                while hidden:
                    bit = hidden & -hidden
                    hidden ^= bit
                    for i in unit:
                        if dom[i] & bit:
                            if dom[i] != bit:
                                assign.append((i, bit))
                            break
            if not assign:
                break
            seed = []
            for i, bit in assign:
                if dom[i] & bit == 0:
                    return None
                if dom[i] != bit:
                    dom[i] = bit
                    seed.append(i)
            if not seed:
                break
            if not propagate(dom, seed):
                return None
            min_cnt = 99
            for d in dom:
                if d & (d - 1):
                    c = d.bit_count()
                    if c < min_cnt:
                        min_cnt = c
                        if c == 2:
                            break
        # pick MRV cell, tie-break by inequality degree
        best = -1
        best_cnt = 99
        best_deg = -1
        for i in range(nn):
            d = dom[i]
            if d & (d - 1):
                cnt = d.bit_count()
                if cnt < best_cnt or (cnt == best_cnt and degree[i] > best_deg):
                    best = i
                    best_cnt = cnt
                    best_deg = degree[i]
                    if cnt == 2 and degree[i] >= 4:
                        break
        if best < 0:
            return dom
        d = dom[best]
        while d:
            bit = d & -d
            d ^= bit
            nd = dom[:]
            nd[best] = bit
            if propagate(nd, [best]):
                r = search(nd)
                if r is not None:
                    return r
        return None

    seed = [i for i, v in enumerate(givens) if v]
    for a, b in ineqs:
        seed.append(a)
        seed.append(b)
    if not propagate(dom, seed):
        return [0] * nn
    sol = search(dom)
    return [d.bit_length() - 1 for d in sol]


def main():
    names = []
    try:
        names = [f for f in os.listdir('/input') if f.endswith('.in')]
    except OSError:
        pass
    if names:
        name = names[0]
        with open('/input/' + name, 'rb') as fh:
            data = fh.read()
    else:
        name = None
        data = sys.stdin.buffer.read()
    nums = list(map(int, data.split()))
    out = []
    if nums:
        t = nums[0]
        pos = 1
        for _ in range(t):
            n = nums[pos]
            k = nums[pos + 1]
            pos += 2
            givens = nums[pos:pos + n * n]
            pos += n * n
            ineqs = []
            for _ in range(k):
                r1, c1, r2, c2 = nums[pos:pos + 4]
                pos += 4
                ineqs.append((r1 * n + c1, r2 * n + c2))
            sol = solve(n, givens, ineqs)
            for r in range(n):
                out.append(' '.join(map(str, sol[r * n:(r + 1) * n])))
    text = '\n'.join(out)
    if text:
        text += '\n'
    if name is not None:
        os.makedirs('/output', exist_ok=True)
        with open('/output/' + name[:-3] + '.out', 'w') as fh:
            fh.write(text)
    else:
        sys.stdout.write(text)


if __name__ == '__main__':
    main()
