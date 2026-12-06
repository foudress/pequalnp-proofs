import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31175

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[3, 4], [5, 6], [7, 8], [1, 2, 4], [1, 2], [0, 2, 6], [0, 2], [0, 1, 8, 9], [0, 1, 9, 10], [0, 1, 10, 11], [0, 1, 11, 12], [0, 1, 12, 13], [0, 1, 13, 14], [0, 1, 14, 15], [0, 1, 15, 16], [0, 1, 16, 17], [0, 1, 17, 18], [0, 1, 18, 19], [0, 1, 19, 20], [0, 1, 20, 21], [0, 1, 21, 22], [0, 1, 22, 23], [0, 1, 23, 24], [0, 1, 24, 25], [0, 1, 25, 26], [0, 1, 26, 27], [0, 1, 27, 28], [0, 1, 28, 29], [0, 1, 29, 30], [0, 1, 30], [0, 1]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 17 ∧ q 0 = 27 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 31).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 31) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 31, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 31) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 31 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 31 ∧ st.testBit v = true}
  have step (v : V) : ∃ w : V, w.val ∈ m v.val := by
    have h := List.all_eq_true.mp hc v.val (List.mem_range.mpr v.property.1)
    simp only [v.property.2, Bool.not_true, Bool.false_or, List.any_eq_true,
      Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨w, hw, hb, ht⟩ := h
    exact ⟨⟨w, hb, ht⟩, sub _ v.property.1 _ hw⟩
  let seq : Nat → V := Nat.rec ⟨x, hx, hs⟩ (fun _ v => (step v).choose)
  exact ⟨fun i => (seq i).val, rfl, fun i => (step (seq i)).choose_spec,
    fun i => (seq i).property⟩

def good (g : Graph) (a b : Nat) : Bool :=
  a.testBit 17 && b.testBit 27 && closed g a && closed g b &&
    (List.range 31).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 31, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 17 < 31) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 27 < 31) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(4, [1, 0, 0, 2, 0, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 1, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27])]
def branches : List (List (Nat × List Nat)) := [br_0]

private def lf_0 : List (Nat × Nat) := [(131089, 2147352550), (131097, 2147352550), (131129, 2147352518), (131161, 2147352486), (131225, 2147352422), (131353, 2147352294), (131609, 2147352038), (132121, 2147351526), (133145, 2147350502), (135193, 2147348454), (139289, 2147344358), (147481, 2147336166), (163865, 2147319782), (196633, 2013331430), (393241, 2013396966), (655385, 2146828262), (1179673, 2146303974), (2228249, 2145255398), (4325401, 2143158246), (8519705, 2138963942), (16908313, 2130575334), (33685529, 2113798118), (67239961, 2080243686), (131238, 2013265945), (268566553, 1878917094), (537002009, 1610481638), (1073872921, 1073610726)]
def leaves : List (List (Nat × Nat)) := [lf_0]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 1 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (31, [])
      decide (v < 31 ∧ (g v).length < 3) && (List.range 31).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 1
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 31, (∀ w ∈ m v, w < 31 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 31) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 31, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 31, w ≠ v → w ∉ g v →
      (∀ u < 31, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
  have ex : ∃ w ∈ m v, w ∉ g v := by
    by_contra! h
    have hs : (m v).toFinset ⊆ (g v).toFinset := fun z hz =>
      List.mem_toFinset.mpr (h z (List.mem_toFinset.mp hz))
    have := Finset.card_le_card hs
    have := List.toFinset_card_le (l := g v)
    have := (deg v hv).2
    omega
  obtain ⟨w, hw, hn⟩ := ex
  obtain ⟨hb, hne⟩ := (deg v hv).1 w hw
  refine h_all w hb hne hn ?_
  intro u hu z hz
  by_cases he : u = v
  · subst u
    rcases (show z = w ∨ z ∈ g v by simpa [extend] using hz) with rfl | hz
    · exact hw
    · exact sub _ hv _ hz
  · exact sub _ hu _ (by simpa [extend, he] using hz)

private theorem sound {m : Graph}
    (deg : ∀ v < 31, (∀ w ∈ m v, w < 31 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 31, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (31, []) = entry at hc
      obtain ⟨v, row⟩ := entry
      obtain ⟨hh, hall⟩ := Bool.and_eq_true_iff.mp hc
      obtain ⟨hv, hl⟩ := of_decide_eq_true hh
      refine step_branch deg v hv g hl sub ?_
      intro w hb hne hn sub'
      have h := List.all_eq_true.mp hall w (List.mem_range.mpr hb)
      simp only [hne, hn, or_self, decide_false, Bool.false_or] at h
      exact ih _ _ sub' h
    · exact good_sound sub hc

private def g_0 : Graph := fun v => base.getD v []

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 2 0 g_0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 31, (∀ w ∈ m v, w < 31 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 31, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  sound deg 2 0 _ sub cert_0

end PEqualNP.Outside.L_lib_31175

theorem PEqualNP.Outside.L_lib_31175 : let N : List (List ℕ) := [[3, 4], [5, 6], [7, 8], [1, 2, 4], [1, 2], [0, 2, 6], [0, 2], [0, 1, 8, 9], [0, 1, 9, 10], [0, 1, 10, 11], [0, 1, 11, 12], [0, 1, 12, 13], [0, 1, 13, 14], [0, 1, 14, 15], [0, 1, 15, 16], [0, 1, 16, 17], [0, 1, 17, 18], [0, 1, 18, 19], [0, 1, 19, 20], [0, 1, 20, 21], [0, 1, 21, 22], [0, 1, 22, 23], [0, 1, 23, 24], [0, 1, 24, 25], [0, 1, 25, 26], [0, 1, 26, 27], [0, 1, 27, 28], [0, 1, 28, 29], [0, 1, 29, 30], [0, 1, 30], [0, 1]]
∀ M : List (List ℕ), M.length = 31 →
  (∀ v : ℕ, v < 31 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 31 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 17 ∧ q 0 = 27 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31175.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
