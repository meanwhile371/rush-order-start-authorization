"""Global fixed-date policies. W = STBY, X = BSTR."""
from routing import Shop, audit, greedy, loss, packed, unpack
from primary import solve


def prefix(d, e, f, m):
    return {u: r for u, r in d.old.items() if r[1] < e or (r[1] < f and (m == 'X' and r[2] <= f or m == 'N'))}
