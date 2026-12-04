"""Report-only exact node partition. Does not read or regenerate proof data.

Correspondence: Band2529ExactSplitV1.exact_partition, with Fin 6 coordinates,
integer K/W cast to reals. Retaining the OLD width in selected coordinates
is essential. Choices are independent across selected coordinates.
"""
from dataclasses import dataclass
from fractions import Fraction
from itertools import product

@dataclass(frozen=True)
class Node:
    K: tuple[int, ...]
    W: tuple[int, ...]
    D: int

    def __post_init__(self):
        if len(self.K) != 6 or len(self.W) != 6:
            raise ValueError("Six free coordinates required")
        if self.D <= 0 or any(w < 0 for w in self.W):
            raise ValueError("Positive denominator and nonnegative widths required")
        if any(type(n) is not int for n in (*self.K, *self.W, self.D)):
            raise TypeError("Exact integer node representation required")

    def contains(self, x: tuple[Fraction, ...]) -> bool:
        if len(x) != 6 or any(not isinstance(q, Fraction) for q in x):
            raise TypeError("Six exact Fraction coordinates required")
        return all(k <= self.D*q <= k+w for k, w, q in zip(self.K, self.W, x))


def children(parent: Node, mask: tuple[bool, ...]) -> tuple[Node, ...]:
    if len(mask) != 6 or any(type(b) is not bool for b in mask):
        raise TypeError("Six Boolean mask coordinates required")
    selected = tuple(i for i, b in enumerate(mask) if b)
    result = []
    for choices in product((False, True), repeat=len(selected)):
        high = dict(zip(selected, choices))
        result.append(Node(
            tuple(2*k + (w if high.get(i, False) else 0)
                  for i, (k, w) in enumerate(zip(parent.K, parent.W))),
            tuple(w if mask[i] else 2*w for i, w in enumerate(parent.W)),
            2*parent.D))
    return tuple(result)


def child_containing(parent: Node, mask: tuple[bool, ...],
                     x: tuple[Fraction, ...]) -> Node:
    """The constructive midpoint choice in parent_has_child (ties go low)."""
    if len(mask) != 6 or any(type(b) is not bool for b in mask):
        raise TypeError("Six Boolean mask coordinates required")
    if not parent.contains(x):
        raise ValueError("Point must belong to the parent")
    high = tuple(mask[i] and 2*parent.D*x[i] > 2*parent.K[i]+parent.W[i]
                 for i in range(6))
    return Node(tuple(2*k+(w if high[i] else 0)
                      for i,(k,w) in enumerate(zip(parent.K,parent.W))),
                tuple(w if mask[i] else 2*w for i,w in enumerate(parent.W)),
                2*parent.D)
