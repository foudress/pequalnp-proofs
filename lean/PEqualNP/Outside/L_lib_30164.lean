import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_30164

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 7], [2, 5], [3, 5], [4, 13], [6, 12], [3, 10], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [6, 15], [4, 14], [4, 6], [0, 6]]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 5 ∧ q 0 = 12 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def closed (g : Graph) (st : Nat) : Bool :=
  (List.range 16).all fun v => !st.testBit v ||
    (g v).any fun w => decide (w < 16) && st.testBit w

private theorem walk {g m : Graph}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    {st x : Nat} (hc : closed g st = true) (hx : x < 16) (hs : st.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 16 ∧ st.testBit (p i) = true := by
  let V := {v : Nat // v < 16 ∧ st.testBit v = true}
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
  a.testBit 5 && b.testBit 12 && closed g a && closed g b &&
    (List.range 16).all fun i => !(a.testBit i && b.testBit i)

private theorem good_sound {g m : Graph} {a b : Nat}
    (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v) (h : good g a b = true) : Apart m := by
  simp only [good, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, ca⟩, cb⟩, hd⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walk sub ca (by decide : 5 < 16) ha
  obtain ⟨q, hq, eq, sq⟩ := walk sub cb (by decide : 12 < 16) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have d := hd (p i) (List.mem_range.mpr (sp i).1)
  rw [(sp i).2, hij, (sq j).2] at d
  contradiction

private def br_0 : List (Nat × List Nat) := [(2, [38, 1, 0, 0, 39, 0, 35, 38, 38, 38, 40, 41, 38, 36, 37, 38]), (14, [42, 2, 42, 43, 0, 43, 0, 42, 42, 42, 44, 45, 42, 43, 0, 42]), (13, [46, 3, 46, 47, 0, 47, 19, 46, 46, 46, 48, 49, 46, 0, 0, 46]), (3, [50, 4, 50, 0, 0, 51, 9, 50, 50, 50, 52, 53, 50, 0, 14, 50]), (9, [54, 0, 0, 5, 55, 6, 54, 54, 54, 0, 56, 57, 54, 58, 59, 54]), (4, [60, 61, 62, 63, 0, 63, 0, 64, 65, 66, 67, 68, 0, 69, 70, 71]), (4, [60, 61, 7, 63, 0, 63, 0, 64, 65, 66, 67, 68, 0, 69, 70, 71]), (6, [0, 0, 8, 72, 73, 72, 0, 74, 75, 76, 77, 78, 79, 80, 81, 79]), (1, [82, 0, 0, 83, 84, 0, 82, 82, 82, 82, 85, 86, 82, 87, 88, 82]), (9, [89, 0, 0, 10, 90, 11, 91, 89, 89, 0, 92, 93, 89, 94, 95, 89]), (4, [60, 61, 62, 63, 0, 63, 0, 64, 65, 66, 67, 68, 0, 69, 70, 71]), (4, [60, 61, 12, 63, 0, 63, 0, 64, 65, 66, 67, 68, 0, 69, 70, 71]), (6, [0, 0, 13, 96, 72, 96, 0, 74, 75, 76, 97, 98, 99, 100, 101, 99]), (1, [82, 0, 0, 83, 102, 0, 82, 82, 82, 82, 103, 104, 82, 87, 88, 82]), (9, [89, 0, 0, 15, 105, 16, 91, 89, 89, 0, 106, 107, 89, 108, 109, 89]), (4, [60, 61, 62, 63, 0, 63, 0, 64, 65, 66, 67, 68, 0, 69, 70, 71]), (4, [60, 61, 17, 63, 0, 63, 0, 64, 65, 66, 67, 68, 0, 69, 70, 71]), (6, [0, 0, 18, 72, 72, 72, 0, 74, 75, 76, 97, 98, 99, 100, 101, 99]), (1, [82, 0, 0, 83, 84, 0, 82, 82, 82, 82, 85, 86, 82, 87, 88, 82]), (3, [50, 20, 50, 0, 0, 51, 25, 50, 50, 50, 52, 53, 50, 0, 30, 50]), (9, [54, 0, 0, 21, 55, 22, 54, 54, 54, 0, 56, 57, 54, 58, 59, 54]), (4, [60, 61, 62, 63, 0, 63, 0, 64, 65, 66, 67, 68, 0, 69, 70, 71]), (4, [60, 61, 23, 63, 0, 63, 0, 64, 65, 66, 67, 68, 0, 69, 70, 71]), (6, [0, 0, 24, 72, 73, 72, 0, 74, 75, 76, 77, 78, 79, 80, 81, 79]), (1, [82, 0, 0, 83, 110, 0, 82, 82, 82, 82, 111, 112, 82, 87, 88, 82]), (9, [89, 0, 0, 26, 90, 27, 113, 89, 89, 0, 92, 93, 89, 94, 95, 89]), (4, [60, 61, 62, 63, 0, 63, 0, 64, 65, 66, 67, 68, 0, 69, 70, 71]), (4, [60, 61, 28, 63, 0, 63, 0, 64, 65, 66, 67, 68, 0, 69, 70, 71]), (6, [0, 0, 29, 96, 72, 96, 0, 74, 75, 76, 97, 98, 99, 100, 101, 99]), (1, [82, 0, 0, 83, 102, 0, 82, 82, 82, 82, 103, 104, 82, 87, 88, 82]), (9, [89, 0, 0, 31, 114, 32, 113, 89, 89, 0, 115, 116, 89, 108, 117, 89]), (4, [60, 61, 62, 63, 0, 63, 0, 64, 65, 66, 67, 68, 0, 69, 70, 71])]
private def br_1 : List (Nat × List Nat) := [(4, [60, 61, 33, 63, 0, 63, 0, 64, 65, 66, 67, 68, 0, 69, 70, 71]), (6, [0, 0, 34, 72, 72, 72, 0, 74, 75, 76, 97, 98, 99, 100, 101, 99]), (1, [82, 0, 0, 83, 110, 0, 82, 82, 82, 82, 111, 112, 82, 87, 88, 82]), (14, [42, 118, 42, 43, 0, 43, 0, 42, 42, 119, 44, 45, 42, 43, 0, 42]), (3, [50, 120, 50, 0, 0, 121, 122, 50, 50, 123, 124, 125, 50, 0, 126, 50]), (13, [46, 127, 46, 128, 0, 128, 129, 46, 46, 130, 131, 132, 46, 0, 0, 46])]
def branches : List (List (Nat × List Nat)) := [br_0, br_1]

private def lf_0 : List (Nat × Nat) := [(122, 37765), (24682, 37781), (24682, 40853), (24682, 39829), (3186, 62349), (24616, 37831), (25640, 37831), (26664, 37831), (3186, 45965), (8232, 37831), (9256, 37831), (10280, 37831), (3186, 37773), (40, 37831), (1064, 37831), (2088, 37831), (42, 37825), (42, 37841), (42, 40913), (42, 39889), (42, 62417), (42, 54225), (953, 36934), (3122, 62413), (3124, 62409), (56, 37831), (952, 36935), (824, 37063), (568, 37319), (1080, 37831), (2104, 37831), (8248, 37831)]
private def lf_1 : List (Nat × Nat) := [(16440, 37831), (33721, 4166), (120, 37767), (42, 36944), (1016, 36871), (888, 36999), (632, 37255), (42, 40016), (42, 38992), (42, 36928), (42, 61520), (42, 53328), (60, 37827), (3124, 62411), (24684, 37779), (24684, 40851), (24684, 39827), (60, 62403), (60, 54211), (122, 37761), (106, 37777), (8234, 37825), (106, 40849), (106, 39825), (106, 62353), (106, 54161), (104, 37767), (1144, 37767), (2168, 37767), (60, 36928), (60, 61504), (60, 53312)]
private def lf_2 : List (Nat × Nat) := [(108, 37779), (108, 40851), (108, 39827), (8234, 37841), (8234, 40913), (8234, 39889), (16426, 46033), (8234, 54225), (8300, 37779), (8300, 40851), (8300, 39827), (24618, 37825), (8298, 37777), (8298, 40849), (8298, 39825), (8298, 54161), (24618, 37829), (25130, 37317), (42, 62421), (40, 62423), (106, 62357), (554, 61909), (1064, 62423), (2088, 62423), (16490, 45973), (8234, 54229), (8232, 54231), (8298, 54165), (8746, 53717), (9256, 54231), (10280, 54231)]
def leaves : List (List (Nat × Nat)) := [lf_0, lf_1, lf_2]

def extend (g : Graph) (v w : Nat) : Graph := fun u => if u = v then w :: g v else g u

def check : Nat → Nat → Graph → Bool
  | 0, _, _ => false
  | d + 1, idx, g =>
    if idx < 38 then
      let (v, row) := (branches.getD (idx / 32) []).getD (idx % 32) (16, [])
      decide (v < 16 ∧ (g v).length < 3) && (List.range 16).all fun w =>
        decide (w = v ∨ w ∈ g v) || check d (row.getD w 0) (extend g v w)
    else
      let k := idx - 38
      let (a, b) := (leaves.getD (k / 32) []).getD (k % 32) (0, 0)
      good g a b

private theorem step_branch {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (v : Nat) (hv : v < 16) (g : Graph) (hl : (g v).length < 3)
    (sub : ∀ u < 16, ∀ w ∈ g u, w ∈ m u)
    (h_all : ∀ w < 16, w ≠ v → w ∉ g v →
      (∀ u < 16, ∀ z ∈ extend g v w u, z ∈ m u) → Apart m) : Apart m := by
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
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (d idx : Nat) (g : Graph) (sub : ∀ v < 16, ∀ w ∈ g v, w ∈ m v)
    (hc : check d idx g = true) : Apart m := by
  induction d generalizing idx g with
  | zero => contradiction
  | succ d ih =>
    unfold check at hc
    split at hc
    · generalize (branches.getD (idx / 32) []).getD (idx % 32) (16, []) = entry at hc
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

private def g_s1 : Graph := extend g_0 2 1

private def g_s2 : Graph := extend g_s1 14 1

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_0 : check 6 3 (extend g_s2 13 1) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_1 : check 6 19 (extend g_s2 13 6) = true := by
  decide +kernel

private theorem node_2 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s2 u, z ∈ m u) : Apart m := by
  refine step_branch deg 13 (by decide) g_s2 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3186) (b := 45965) sub' (by decide)
  · exact sound deg 6 3 _ sub' cert_0
  · exact good_sound (a := 3186) (b := 45965) sub' (by decide)
  · exact good_sound (a := 8232) (b := 37831) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 8232) (b := 37831) sub' (by decide)
  · exact sound deg 6 19 _ sub' cert_1
  · exact good_sound (a := 3186) (b := 45965) sub' (by decide)
  · exact good_sound (a := 3186) (b := 45965) sub' (by decide)
  · exact good_sound (a := 3186) (b := 45965) sub' (by decide)
  · exact good_sound (a := 9256) (b := 37831) sub' (by decide)
  · exact good_sound (a := 10280) (b := 37831) sub' (by decide)
  · exact good_sound (a := 3186) (b := 45965) sub' (by decide)
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 3186) (b := 45965) sub' (by decide)

private theorem node_1 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_s1 u, z ∈ m u) : Apart m := by
  refine step_branch deg 14 (by decide) g_s1 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 3186) (b := 62349) sub' (by decide)
  · exact node_2 deg sub'
  · exact good_sound (a := 3186) (b := 62349) sub' (by decide)
  · exact good_sound (a := 24616) (b := 37831) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 24616) (b := 37831) sub' (by decide)
  · exact absurd (by decide) hn
  · exact good_sound (a := 3186) (b := 62349) sub' (by decide)
  · exact good_sound (a := 3186) (b := 62349) sub' (by decide)
  · exact good_sound (a := 3186) (b := 62349) sub' (by decide)
  · exact good_sound (a := 25640) (b := 37831) sub' (by decide)
  · exact good_sound (a := 26664) (b := 37831) sub' (by decide)
  · exact good_sound (a := 3186) (b := 62349) sub' (by decide)
  · exact good_sound (a := 24616) (b := 37831) sub' (by decide)
  · exact absurd rfl hne
  · exact good_sound (a := 3186) (b := 62349) sub' (by decide)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_2 : check 2 35 (extend g_0 2 6) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_3 : check 2 36 (extend g_0 2 13) = true := by
  decide +kernel

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
private theorem cert_4 : check 2 37 (extend g_0 2 14) = true := by
  decide +kernel

private theorem node_0 {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ u < 16, ∀ z ∈ g_0 u, z ∈ m u) : Apart m := by
  refine step_branch deg 2 (by decide) g_0 (by decide) sub ?_
  intro w hw hne hn sub'
  interval_cases w
  · exact good_sound (a := 122) (b := 37765) sub' (by decide)
  · exact node_1 deg sub'
  · exact absurd rfl hne
  · exact absurd (by decide) hn
  · exact good_sound (a := 24682) (b := 37781) sub' (by decide)
  · exact absurd (by decide) hn
  · exact sound deg 2 35 _ sub' cert_2
  · exact good_sound (a := 122) (b := 37765) sub' (by decide)
  · exact good_sound (a := 122) (b := 37765) sub' (by decide)
  · exact good_sound (a := 122) (b := 37765) sub' (by decide)
  · exact good_sound (a := 24682) (b := 40853) sub' (by decide)
  · exact good_sound (a := 24682) (b := 39829) sub' (by decide)
  · exact good_sound (a := 122) (b := 37765) sub' (by decide)
  · exact sound deg 2 36 _ sub' cert_3
  · exact sound deg 2 37 _ sub' cert_4
  · exact good_sound (a := 122) (b := 37765) sub' (by decide)

private theorem root {m : Graph}
    (deg : ∀ v < 16, (∀ w ∈ m v, w < 16 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 16, ∀ w ∈ g_0 v, w ∈ m v) : Apart m :=
  node_0 deg sub

end PEqualNP.Outside.L_lib_30164

theorem PEqualNP.Outside.L_lib_30164 : let N : List (List ℕ) := [[1, 7], [2, 5], [3, 5], [4, 13], [6, 12], [3, 10], [0, 1], [1, 8], [2, 9], [1, 2], [3, 11], [3, 4], [6, 15], [4, 14], [4, 6], [0, 6]]
∀ M : List (List ℕ), M.length = 16 →
  (∀ v : ℕ, v < 16 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 16 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 5 ∧ q 0 = 12 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_30164.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
