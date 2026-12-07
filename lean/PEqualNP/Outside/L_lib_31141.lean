import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31141

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[11, 12], [15, 16], [17, 18], [4, 19], [20, 21], [23, 24], [7, 27], [28, 29], [31, 32], [0, 10], [0, 37], [1, 2, 12, 13], [1, 2, 13, 14], [1, 2, 14], [1, 2], [2, 3, 16], [2, 3], [3, 4, 18], [3, 4], [4, 5], [5, 6, 21, 22], [5, 6, 22], [5, 6], [6, 7, 24, 25], [6, 7, 25, 26], [6, 7, 26], [6, 7], [7, 8], [8, 9, 29, 30], [8, 9, 30], [8, 9], [9, 10, 32, 33], [9, 10, 33, 34], [9, 10, 34, 35], [9, 10, 35, 36], [9, 10, 36], [9, 10], [0, 1]]

def dom0 : List Nat := [274877900798, 274877808637, 274877513723, 274877382631, 274874761199, 274852741087, 274743689023, 274072600447, 268435455743, 274877905406, 137438952446, 12294, 24582, 16390, 274877890553, 65548, 274877841395, 262168, 274877644775, 274877382607, 6291552, 4194400, 274873712543, 50331840, 100663488, 67109056, 274810797887, 274743688831, 1610613504, 1073742592, 273804164351, 12884903424, 25769805312, 51539609088, 103079216640, 68719478272, 206158428671, 137438953468]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 15 ∧ q 0 = 18 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 38, ∃ w < 38, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 38) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 38).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 15 && b.testBit 18 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 38) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 38 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 38 ∧ s.testBit y = true}
  have step (y : V) : ∃ w : V, w.val ∈ m y.val := by
    have h := List.all_eq_true.mp hc y.val (List.mem_range.mpr y.property.1)
    simp only [y.property.2, Bool.not_true, Bool.false_or, gok, Bool.or_eq_true,
      List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rcases h with ⟨w, hw, hb, ht⟩ | hdom
    · exact ⟨⟨w, hb, ht⟩, sub _ y.property.1 _ hw⟩
    · obtain ⟨w, hb, hdw, hwm⟩ := hI y.val y.property.1
      have hbit : ((d.getD y.val 0) &&& s).testBit w = true := by rw [hdom]; exact hdw
      rw [Nat.testBit_and, Bool.and_eq_true] at hbit
      exact ⟨⟨w, hb, hbit.2⟩, hwm⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ y => (step y).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

private theorem goodD_sound {m : Graph} {d : List Nat} {a b : Nat}
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 15 < 38) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 18 < 38) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 2282917205, 272594989738, 0, 0), (0, 2282916692, 272594990251, 0, 0), (0, 2282918741, 272594988202, 0, 0), (0, 4430400341, 270447506602, 0, 0), (0, 2283965269, 272593941674, 0, 0), (0, 2282919253, 272594987690, 0, 0), (0, 4430400853, 270447506090, 0, 0), (0, 274599247191, 278659752, 0, 0), (0, 139721868630, 135156038313, 0, 0), (0, 141869352278, 133008554665, 0, 0), (0, 274599216470, 278690473, 0, 0), (0, 277580461, 274600326482, 0, 0), (0, 277582509, 274600324434, 0, 0), (0, 546015917, 274331891026, 0, 0), (0, 285969069, 274591937874, 0, 0), (0, 2282914644, 270715944107, 0, 0), (0, 4430398292, 268568460459, 0, 0), (0, 2283963220, 270714895531, 0, 0), (0, 2551350228, 270715943979, 0, 0), (0, 4698833876, 268568460331, 0, 0), (0, 269650645, 274608256298, 0, 0), (0, 2014478548, 272863428395, 0, 0), (0, 538086101, 274339820842, 0, 0), (0, 2552398804, 270714895403, 0, 0), (0, 139721868630, 135156007593, 0, 0), (0, 141869352278, 133008523945, 0, 0), (0, 274599247190, 278659753, 0, 0), (0, 277580461, 274600297808, 0, 0), (0, 546015917, 274331862352, 0, 0), (0, 285969069, 274591909200, 0, 0), (0, 139721868628, 135156038315, 0, 0), (0, 139721870676, 135156036267, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 139721872724, 135156034219, 0, 0), (0, 139721876820, 135156030123, 0, 0), (0, 139721885012, 135156021931, 0, 0), (0, 2551350228, 270590114859, 0, 0), (0, 4698833876, 268442631211, 0, 0), (0, 269650645, 274482427178, 0, 0), (0, 2014478548, 272737599275, 0, 0), (0, 538086101, 274213991722, 0, 0), (0, 2552398804, 270589066283, 0, 0), (0, 277580461, 137161344336, 0, 0), (0, 546015917, 136892908880, 0, 0), (0, 285969069, 137152955728, 0, 0), (0, 2282915156, 272594991787, 0, 0), (0, 2282917204, 272594989739, 0, 0), (0, 2282919252, 272594987691, 0, 0), (0, 2282923348, 272594983595, 0, 0), (0, 2282931540, 272594975403, 0, 0), (0, 277580461, 137161343312, 0, 0), (0, 546015917, 136892907856, 0, 0), (0, 285969069, 137152954704, 0, 0), (0, 101067161940, 173810745003, 0, 0), (0, 135426931031, 139450975912, 0, 0), (0, 272865855829, 2012051114, 0, 0), (0, 2559738868, 270583823371, 0, 0), (0, 4707222516, 268436339723, 0, 0), (0, 278039285, 274476135690, 0, 0), (0, 2022867188, 272731307787, 0, 0), (0, 546474741, 274207700234, 0, 0), (0, 278039221, 274599867722, 0, 0), (0, 2426112973, 123994160, 0, 0), (0, 93028396, 274784878545, 0, 0), (0, 277543593, 274600363350, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 14, 274784878545, 62, 63), (2, 26, 123994160, 61, 64), (2, 19, 274599867722, 60, 65), (2, 19, 274207700234, 59, 66), (2, 19, 272731307787, 58, 67), (2, 19, 274476135690, 57, 68), (2, 19, 268436339723, 56, 69), (2, 19, 270583823371, 55, 70), (2, 36, 272865855829, 54, 71), (2, 36, 135426931031, 53, 72), (2, 36, 101067161940, 52, 73), (2, 36, 137152954704, 51, 74), (2, 36, 136892907856, 50, 75), (2, 36, 137161343312, 49, 76), (2, 10, 2282931540, 48, 77), (2, 10, 2282923348, 47, 78), (2, 10, 2282919252, 46, 79), (2, 10, 2282917204, 45, 80), (2, 10, 2282915156, 44, 81), (2, 10, 137152955728, 43, 82), (2, 10, 136892908880, 42, 83), (2, 10, 137161344336, 41, 84), (2, 5, 270589066283, 40, 85), (2, 5, 274213991722, 39, 86), (2, 5, 272737599275, 38, 87), (2, 5, 274482427178, 37, 88), (2, 5, 268442631211, 36, 89), (2, 5, 270590114859, 35, 90), (2, 37, 139721885012, 34, 91), (2, 37, 139721876820, 33, 92), (2, 37, 139721872724, 32, 93), (2, 37, 139721870676, 31, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 37, 139721868628, 30, 95), (2, 37, 274591909200, 29, 96), (2, 37, 274331862352, 28, 97), (2, 37, 274600297808, 27, 98), (2, 0, 278659753, 26, 99), (2, 0, 133008523945, 25, 100), (2, 0, 135156007593, 24, 101), (2, 26, 270714895403, 23, 102), (2, 26, 274339820842, 22, 103), (2, 26, 272863428395, 21, 104), (2, 26, 274608256298, 20, 105), (2, 26, 268568460331, 19, 106), (2, 26, 270715943979, 18, 107), (2, 7, 270714895531, 17, 108), (2, 7, 268568460459, 16, 109), (2, 7, 270715944107, 15, 110), (2, 1, 274591937874, 14, 111), (2, 1, 274331891026, 13, 112), (2, 1, 274600324434, 12, 113), (2, 1, 274600326482, 11, 114), (2, 14, 278690473, 10, 115), (2, 14, 133008554665, 9, 116), (2, 14, 135156038313, 8, 117), (2, 9, 278659752, 7, 118), (2, 9, 270447506090, 6, 119), (2, 9, 272594987690, 5, 120), (2, 30, 272593941674, 4, 121), (2, 30, 270447506602, 3, 122), (2, 30, 272594988202, 2, 123), (2, 30, 272594990251, 1, 124), (2, 9, 272594989738, 0, 125)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 38) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 38) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 38
  · obtain ⟨w, hwn, hdw, hwm⟩ := hI x hx
    by_cases hmw : mask.testBit w = true
    · left
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
    · right
      intro y hy
      by_cases hyx : y = x
      · subst hyx
        refine ⟨w, hwn, ?_, hwm⟩
        simp [List.getD_eq_getElem?_getD, hlen, hy, Nat.testBit_xor, Nat.testBit_and, hmw]
        simpa [List.getD_eq_getElem?_getD, hlen, hy] using hdw
      · simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
        exact hI y hy
  · left
    intro y hy
    have hyx : y ≠ x := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hyx)]
    exact hI y hy

private theorem soundD {m : Graph}
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 38) (hI : Inv m d)
    (hc : checkD f idx d = true) : Apart m := by
  induction f generalizing idx d with
  | zero => contradiction
  | succ f ih =>
    unfold checkD at hc
    generalize (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0) = entry at hc
    obtain ⟨tag, a, b, c, e⟩ := entry
    by_cases h0 : (tag == 0) = true
    · simp only [h0, ↓reduceIte] at hc
      exact goodD_sound sub hI hc
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hc
      by_cases h1 : (tag == 1) = true
      · simp only [h1, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
        obtain ⟨w, _, hdw, _⟩ := hI a hc.1
        rw [hc.2] at hdw
        simp at hdw
      · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hc
        rcases inv_split hI hlen a b with hL | hR
        · exact ih c _ (by simp [hlen]) hL hc.1
        · exact ih e _ (by simp [hlen]) hR hc.2

private theorem dom0_extra_ok :
    (List.range 38).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 38).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 38).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 38) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 38, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 38, (∀ w ∈ m x, w < 38 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
  intro x hx
  by_cases hlt : (base.getD x []).dedup.length < 3
  · have ex : ∃ w ∈ m x, w ∉ base.getD x [] := by
      by_contra! h
      have hs : (m x).toFinset ⊆ (base.getD x []).toFinset := fun z hz =>
        List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
      have h1 := Finset.card_le_card hs
      have h2 : (base.getD x []).toFinset.card ≤ (base.getD x []).dedup.length := by
        rw [← List.toFinset_dedup]
        exact List.toFinset_card_le (l := (base.getD x []).dedup)
      have h3 := (deg x hx).2
      omega
    obtain ⟨w, hwm, hwn⟩ := ex
    obtain ⟨hwb, hwne⟩ := (deg x hx).1 w hwm
    have h1 := List.all_eq_true.mp dom0_extra_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_true, Bool.not_true, Bool.false_or, List.all_eq_true] at h1
    have h2 := h1 w (List.mem_range.mpr hwb)
    simp only [hwne, hwn, or_self, decide_false, Bool.false_or] at h2
    exact ⟨w, hwb, h2, hwm⟩
  · have h1 := List.all_eq_true.mp dom0_base_ok x (List.mem_range.mpr hx)
    simp only [hlt, decide_false, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h1
    obtain ⟨w, hw, hwb, hdw⟩ := h1
    exact ⟨w, hwb, hdw, sub x hx w hw⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_dom : checkD 65 126 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 38, (∀ w ∈ m v, w < 38 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 38, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 65 126 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31141

theorem PEqualNP.Outside.L_lib_31141 : let N : List (List ℕ) := [[11, 12], [15, 16], [17, 18], [4, 19], [20, 21], [23, 24], [7, 27], [28, 29], [31, 32], [0, 10], [0, 37], [1, 2, 12, 13], [1, 2, 13, 14], [1, 2, 14], [1, 2], [2, 3, 16], [2, 3], [3, 4, 18], [3, 4], [4, 5], [5, 6, 21, 22], [5, 6, 22], [5, 6], [6, 7, 24, 25], [6, 7, 25, 26], [6, 7, 26], [6, 7], [7, 8], [8, 9, 29, 30], [8, 9, 30], [8, 9], [9, 10, 32, 33], [9, 10, 33, 34], [9, 10, 34, 35], [9, 10, 35, 36], [9, 10, 36], [9, 10], [0, 1]]
∀ M : List (List ℕ), M.length = 38 →
  (∀ v : ℕ, v < 38 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 38 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 15 ∧ q 0 = 18 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31141.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
