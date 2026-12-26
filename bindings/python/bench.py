"""Revenue per region with one order changed: the engine against plain Python."""

import time

from dbspmini import table

orders = table("orders", customer=int, id=int, amount=int)
customers = table("customers", customer=int, region=int)
revenue = orders.join(customers, on="customer").group_by("region").sum("amount", "revenue")


def by_hand(os, cs):
    region, total = dict(cs), {}
    for c, _, a in os:
        r = region.get(c)
        if r is not None:
            total[r] = total.get(r, 0) + a
    return total


def ms(f):
    t = time.perf_counter()
    r = f()
    return r, (time.perf_counter() - t) * 1000


print("| orders | one change | first load | plain Python, from scratch |")
print("|---:|---:|---:|---:|")
for n in (1_000, 10_000, 100_000, 1_000_000):
    os = [(i * 7919 % (n // 10), i, i % 100) for i in range(n)]
    cs = [(c, c % 50) for c in range(n // 10)]
    live = revenue.start()
    _, load = ms(lambda: live.push(insert={orders: os, customers: cs}))
    want, hand = ms(lambda: by_hand(os, cs))
    assert live.rows() == {r: 1 for r in want.items()}
    k = 5000

    def change():
        for j in range(k):
            c, i, a = os[j % n]
            v = j // n
            live.push(delete={orders: [(c, i, a + v)]}, insert={orders: [(c, i, a + v + 1)]})

    _, t = ms(change)
    assert sum(r[1] for r in live.rows()) == sum(want.values()) + k
    print(f"| {n} | {t / k * 1000:.1f} µs | {load:.1f} ms | {hand:.2f} ms |")
