Rules: 1, 5, 7, 8, 13, 15, 18, 21, 22.

# Q80 slow core feasibility query

The one existential query is whether real (p,q) in the original guarded domain make the fixed tuple (g=(1,3,4,5,7,p,q)) have no clear point in (W=[1,7]\cup[9,15]), with phase (g_iR/8). This core is the first five readings of the recorded Q80 arrangement. Any admissible tuple is a positive distinct physical arrangement with speeds (a) and (a+d) for each (d\in g), for any (a>0), taking runner (a) as subject. The minimum disparity is 1.

## Exact real domain

The original numerical guards become (17<p<42), (51<q<189), and (q<7p). Indeed (6g_4=42), (27g_4=189), (75g_3=375>189), and (3g_4=21<125=25g_3). Pin and order follow from the core and (7<17<p<42<51<q). Positivity makes (x=1/p, y=1/q) a bijective change of coordinates on the domain. Its constraints are (1/42<x<1/17), (1/189<y<1/51), and (x<7y).

At (R\in W), the strict active set of a reading (d) is the union of the open intervals (((8k-1)/d,(8k+1)/d)) over integer (k). Only positive (k) can matter for (p,q>17), since (dR>17). If an interval meets (W), then (8k-1<dR<15U), where the strict upper rate bound (U) is 42 for (p) and 189 for (q). Consequently (k<(15U+1)/8), giving (k\le78) and (k\le354), respectively. The same ranges include any zone whose right endpoint belongs to (W). These are label ranges for the two specified bands. The resulting linear endpoints are ((8k\pm1)x) and ((8k\pm1)y).

## Exact encoding of the two bands

**[PROVISIONAL: covering] This argument supports exact fixed-core noBand membership.** The source `intersect_clear` computes the common clear cells of (1,3,4,5,7) in (W) by taking closed intersections with each reader's clear bands. The script imports that existing routine with the source `__main__` guard inactive. The resulting 16 cells, grouped by band, are

| Saved band | Closed slow clear cells |
|---|---|
| ([1,7]) | ({1}, [9/7,7/5], {3}, [25/7,15/4], [17/4,31/7], {5}, [33/5,47/7], {7}) |
| ([9,15]) | ({9}, [65/7,47/5], {11}, [81/7,47/4], [49/4,87/7], {13}, [73/5,103/7], {15}) |

For each slow clear cell ([a,b]), noBand requires all of ([a,b]) to lie in the union of the two open active-zone families. This is equivalent to these two conditions.

1. The left endpoint (a) lies strictly inside a (p)-zone or a (q)-zone.
2. Every right endpoint of either family that lies in ([a,b]), including equality at (a) or (b), lies strictly inside a zone of the other family.

Necessity of condition 2 uses the positive gap between distinct zones of one reading. One of its own right endpoints belongs to none of its open zones, so the other family must cover it. For sufficiency, take the connected component of the finite open union containing (a). If it fails to contain all of ([a,b]), its right endpoint (c\in[a,b]) is an actual right endpoint of one of the finitely many zones and is outside the union. Condition 2 rules this out. This proof includes the singleton case and preserves exact boundary ties. In the code, the antecedent “belongs to a slow cell” is shared across both bands for each zone endpoint, which is equivalent to issuing one implication per cell.

## Execution and receipt

After review, invoke `single_feasibility_v1.py` using the Python executable recorded in `ENVIRONMENT_v1.json`. The script writes `QUERY_v1.smt2` exclusively, calls the QF_LRA solver once, and writes `RESULT.json` exclusively. The 60,000 ms timeout is an operational setting. An `unknown` result is recorded with its solver reason. A SAT model is converted from exact rationals, checked against all original guards, and independently checked against the original `full_clear` routine. A verification failure is recorded as such. The script stops after this check, before any cascade or new consultation. An UNSAT result is a solver result about this fixed core and these bands. It supplies no claim about the full comparable family or arbitrary-time isolation.
