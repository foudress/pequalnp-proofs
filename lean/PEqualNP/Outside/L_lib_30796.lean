import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30796

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 2], [2, 13], [3, 4], [4, 5], [5, 6], [6, 7], [7, 15], [8, 9], [9, 16], [10, 17], [11, 12], [0, 12], [0, 1], [2, 14], [2, 3], [7, 8], [9, 10], [10, 11]]

def dom0 : List Nat := [262136, 253945, 262115, 262087, 262031, 261919, 229183, 261247, 195839, 129535, 254975, 255998, 258044, 237563, 245747, 228991, 195071, 127999]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 18, ∃ w < 18, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 18) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 18).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 2 && b.testBit 5 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 18) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 18 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 18 ∧ s.testBit y = true}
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
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 2 < 18) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 5 < 18) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 103764, 158379, 0, 0), (0, 99668, 162475, 0, 0), (0, 99669, 162474, 0, 0), (0, 99671, 162472, 0, 0), (0, 103774, 133793, 0, 0), (0, 103766, 158377, 0, 0), (0, 98644, 163499, 0, 0), (0, 98645, 163498, 0, 0), (0, 98647, 163496, 0, 0), (0, 100693, 161450, 0, 0), (0, 104789, 157354, 0, 0), (0, 231765, 30378, 0, 0), (0, 33108, 229035, 0, 0), (0, 33109, 229034, 0, 0), (0, 33111, 229032, 0, 0), (0, 35157, 226986, 0, 0), (0, 39253, 222890, 0, 0), (0, 166229, 95914, 0, 0), (0, 103773, 133792, 0, 0), (0, 103765, 158378, 0, 0), (0, 32852, 229291, 0, 0), (0, 32853, 229290, 0, 0), (0, 32855, 229288, 0, 0), (0, 167509, 94634, 0, 0), (0, 38997, 223146, 0, 0), (0, 232021, 30122, 0, 0), (0, 101724, 131744, 0, 0), (0, 101716, 160427, 0, 0), (0, 101724, 672, 0, 0), (0, 101716, 29355, 0, 0), (0, 5, 262138, 0, 0), (0, 6, 262137, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 8196, 253947, 0, 0), (0, 16388, 245755, 0, 0), (0, 200581, 61562, 0, 0), (0, 6149, 255994, 0, 0), (0, 12, 262131, 0, 0), (0, 24590, 237553, 0, 0), (0, 20, 262123, 0, 0), (0, 21, 262122, 0, 0), (0, 23, 262120, 0, 0), (0, 200597, 61546, 0, 0), (0, 6165, 255978, 0, 0), (0, 126237, 131808, 0, 0), (0, 128286, 133857, 0, 0), (0, 126237, 736, 0, 0), (0, 128285, 133856, 0, 0), (0, 126748, 224, 0, 0), (0, 102228, 28843, 0, 0), (0, 101205, 160938, 0, 0), (0, 36693, 94378, 0, 0), (0, 230228, 31915, 0, 0), (0, 237517, 48, 0, 0), (0, 32980, 229163, 0, 0), (0, 4053, 61482, 0, 0), (0, 57500, 96, 0, 0), (0, 229215, 32928, 0, 0), (0, 84, 262059, 0, 0), (0, 32916, 229227, 0, 0), (0, 24604, 237537, 0, 0), (0, 103750, 158393, 0, 0), (0, 24604, 233440, 0, 0), (0, 24604, 230368, 0, 0), (0, 24604, 237539, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 24604, 237536, 0, 0), (0, 24604, 231392, 0, 0), (0, 24604, 99296, 0, 0), (0, 24604, 98784, 0, 0), (0, 24604, 32864, 0, 0), (0, 24604, 33248, 0, 0), (0, 57422, 204721, 0, 0), (0, 25870, 236273, 0, 0), (0, 28686, 233457, 0, 0), (0, 90126, 172017, 0, 0), (0, 133773, 103794, 0, 0), (0, 8212, 253931, 0, 0), (0, 16412, 245731, 0, 0), (0, 133773, 111986, 0, 0), (0, 16404, 245739, 0, 0), (0, 28, 262115, 0, 0), (0, 133773, 128370, 0, 0), (2, 14, 262115, 79, 80), (2, 4, 16404, 78, 81), (2, 13, 111986, 77, 82), (2, 13, 245731, 76, 83), (2, 4, 8212, 75, 84), (2, 1, 103794, 74, 85), (2, 3, 90126, 73, 86), (2, 3, 28686, 72, 87), (2, 3, 25870, 71, 88), (2, 3, 57422, 70, 89), (2, 8, 33248, 69, 90), (2, 15, 32864, 68, 91), (2, 16, 98784, 67, 92), (2, 9, 99296, 66, 93), (2, 10, 231392, 65, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 237536, 64, 95), (2, 1, 237539, 63, 96), (2, 17, 230368, 62, 97), (2, 11, 233440, 61, 98), (2, 2, 103750, 60, 99), (2, 0, 237537, 59, 100), (2, 4, 32916, 58, 101), (2, 6, 84, 57, 102), (2, 7, 32928, 56, 103), (2, 6, 96, 55, 104), (2, 5, 61482, 54, 105), (2, 5, 229163, 53, 106), (2, 5, 48, 52, 107), (2, 7, 31915, 51, 108), (2, 7, 94378, 50, 109), (2, 7, 160938, 49, 110), (2, 7, 28843, 48, 111), (2, 7, 224, 47, 112), (2, 11, 133856, 46, 113), (2, 9, 736, 45, 114), (2, 0, 133857, 44, 115), (2, 17, 131808, 43, 116), (2, 4, 6165, 42, 117), (2, 4, 200597, 41, 118), (2, 4, 23, 40, 119), (2, 4, 21, 39, 120), (2, 4, 20, 38, 121), (2, 3, 24590, 37, 122), (2, 3, 12, 36, 123), (2, 2, 6149, 35, 124), (2, 2, 200581, 34, 125), (2, 2, 16388, 33, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 2, 8196, 32, 127), (2, 2, 6, 31, 128), (2, 2, 5, 30, 129), (2, 9, 29355, 29, 130), (2, 9, 672, 28, 131), (2, 17, 160427, 27, 132), (2, 17, 131744, 26, 133), (2, 15, 232021, 25, 134), (2, 15, 38997, 24, 135), (2, 15, 167509, 23, 136), (2, 15, 32855, 22, 137), (2, 15, 32853, 21, 138), (2, 15, 32852, 20, 139), (2, 11, 158378, 19, 140), (2, 11, 133792, 18, 141), (2, 8, 166229, 17, 142), (2, 8, 39253, 16, 143), (2, 8, 35157, 15, 144), (2, 8, 33111, 14, 145), (2, 8, 33109, 13, 146), (2, 8, 33108, 12, 147), (2, 16, 231765, 11, 148), (2, 16, 104789, 10, 149), (2, 16, 100693, 9, 150), (2, 16, 98647, 8, 151), (2, 16, 98645, 7, 152), (2, 16, 98644, 6, 153), (2, 0, 158377, 5, 154), (2, 0, 133793, 4, 155), (2, 10, 99671, 3, 156), (2, 10, 99669, 2, 157), (2, 10, 99668, 1, 158)]
private def nd_5 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 103764, 0, 159)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4, nd_5]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 18) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 18) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 18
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
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 18) (hI : Inv m d)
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
    (List.range 18).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 18).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 18).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 18) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 18, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 18, (∀ w ∈ m x, w < 18 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 82 160 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 18, (∀ w ∈ m v, w < 18 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 18, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 82 160 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_30796

theorem PEqualNP.Outside.L_lib_30796 : let N : List (List ℕ) := [[1, 2], [2, 13], [3, 4], [4, 5], [5, 6], [6, 7], [7, 15], [8, 9], [9, 16], [10, 17], [11, 12], [0, 12], [0, 1], [2, 14], [2, 3], [7, 8], [9, 10], [10, 11]]
∀ M : List (List ℕ), M.length = 18 →
  (∀ v : ℕ, v < 18 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 18 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 2 ∧ q 0 = 5 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30796.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
