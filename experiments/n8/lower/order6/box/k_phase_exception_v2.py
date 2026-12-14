"""E1099 exception study, part 2: just off (w, c) = (3/8, 0), where the isolated clear points of part 1 vanish.
Same exact blocking search (k_phase_exception_v1), ghost-6 cases, at nearby (w, c)."""
exec(open("k_phase_exception_v1.py").read().split("for w in (F(3, 8), F(5, 8)):")[0])
for (w, c, R1, R2, name) in [(F(3, 8) + F(1, 512), F(0), (F(3, 4), F(2)), (F(7, 4), F(3)), "G6Q"),
                             (F(3, 8) - F(1, 512), F(0), (F(3, 4), F(2)), (F(7, 4), F(3)), "G6Q"),
                             (F(3, 8) + F(1, 512), F(-1, 1024), (F(1), F(9, 4)), (F(2), F(13, 4)), "G6P"),
                             (F(5, 8) - F(1, 512), F(1, 1024), (F(3, 4), F(2)), (F(7, 4), F(3)), "G6Q")]:
    iv, pts = clear_set(w, c, 2)
    found = []
    for i in range(0, 21):
        y1 = R1[0] + (R1[1] - R1[0]) * i / 20
        for j in range(0, 21):
            y2 = R2[0] + (R2[1] - R2[0]) * j / 20
            for a in range(48):
                B1 = blocked_intervals(y1, F(a, 48))
                for b in range(48):
                    if covered(iv, pts, B1 + blocked_intervals(y2, F(b, 48))):
                        found.append((str(y1), str(y2), str(F(a, 48)), str(F(b, 48))))
    print(name, "w =", w, "c =", c, "| clear intervals", len(iv), "isolated", len(pts), "| exact blockings on grid:", len(found), found[:4], flush=True)
