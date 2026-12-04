import Fresh.TailStrip49Compute

namespace Fresh.TailStrip49

/-- Closed faces of radius one around the even centers
used for the slow prefix. The rates are clipped to the requested cap. -/
def prefixRoot (cap a b c d e : Nat) : Box :=
  let centers (i : Fin 5) := match i.val with
    | 0 => a
    | 1 => b
    | 2 => c
    | 3 => d
    | _ => e
  ⟨fun i => (2 * centers i - 1) * scale,
   fun i => min cap (2 * centers i + 1) * scale⟩

def checkPrefixGroup (cap den depth e : Nat) : Bool :=
  (List.range' 1 e).all fun a =>
  (List.range' a (e+1-a)).all fun b =>
  (List.range' b (e+1-b)).all fun c =>
  (List.range' c (e+1-c)).all fun d =>
    coverWith (widthCover den) (prefixRoot cap a b c d e) depth

def checkPrefix (cap den depth : Nat) : Bool :=
  (List.range' 1 ((cap+1)/2)).all (checkPrefixGroup cap den depth)

def checkPrefixParallel (cap den depth : Nat) : Bool :=
  (((List.range' 1 ((cap+1)/2)).reverse).map
    (fun e => Task.spawn fun _ => checkPrefixGroup cap den depth e)).all Task.get

theorem checkPrefixParallel_eq (cap den depth : Nat) :
    checkPrefixParallel cap den depth = checkPrefix cap den depth := by
  simp [checkPrefixParallel, checkPrefix, List.all_map, Function.comp_def, Task.spawn]

end Fresh.TailStrip49

namespace Fresh.TailStrip49

/-- A five-reading prefix uses the same cells, with a second copy of the
pinned reading in the first unpinned slot. Its root count is four-dimensional. -/
def fivePrefixRoot (cap b c d e : Nat) : Box :=
  let box := prefixRoot cap 1 b c d e
  ⟨box.lo, fun i => if i = 0 then scale else box.hi i⟩

def checkFivePrefixGroup (cap den depth e : Nat) : Bool :=
  (List.range' 1 e).all fun b =>
    (List.range' b (e+1-b)).all fun c =>
      (List.range' c (e+1-c)).all fun d =>
        coverWith (widthCover den) (fivePrefixRoot cap b c d e) depth

def checkFivePrefix (cap den depth : Nat) : Bool :=
  (((List.range' 1 ((cap+1)/2)).reverse).map
    (fun e => Task.spawn fun _ => checkFivePrefixGroup cap den depth e)).all Task.get

end Fresh.TailStrip49
