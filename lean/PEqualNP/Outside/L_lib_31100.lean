import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31100

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 20], [2, 39], [3, 22], [1, 4], [5, 24], [1, 6], [7, 26], [1, 8], [9, 28], [1, 10], [11, 30], [1, 12], [13, 32], [1, 14], [15, 34], [1, 16], [17, 36], [1, 18], [19, 38], [0, 1], [18, 21], [1, 22], [19, 23], [3, 24], [19, 25], [5, 26], [19, 27], [7, 28], [19, 29], [9, 30], [19, 31], [11, 32], [19, 33], [13, 34], [19, 35], [15, 36], [19, 37], [17, 38], [19, 39], [19, 20]]

def dom0 : List Nat := [1099510579196, 549755813881, 1099507433459, 1099511627749, 1099494850511, 1099511627677, 1099444518719, 1099511627389, 1099243191551, 1099511626237, 1098437882879, 1099511621629, 1095216648191, 1099511603197, 1082331709439, 1099511529469, 1030791954431, 1099511234557, 824632934399, 1099511103484, 1099508219903, 1099505336317, 1099498520575, 1099486461943, 1099460771839, 1099410964447, 1099309776895, 1099108974463, 1098705797119, 1097901014527, 1096289878015, 1093069174783, 1086626201599, 1073741815807, 1047971495935, 996432379903, 893352673279, 687194636287, 274877382655, 549754241023]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 40, ∃ w < 40, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 40) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 40).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 1 && b.testBit 2 && ((a &&& b) == 0) && closedD d a && closedD d b

private theorem walkD {m : Graph} {d : List Nat}
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d)
    {s x : Nat} (hc : closedD d s = true) (hx : x < 40) (hs : s.testBit x = true) :
    ∃ p : Nat → Nat, p 0 = x ∧ (∀ i, p (i + 1) ∈ m (p i)) ∧
      ∀ i, p i < 40 ∧ s.testBit (p i) = true := by
  let V := {y : Nat // y < 40 ∧ s.testBit y = true}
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
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (hI : Inv m d) (h : goodD d a b = true) : Apart m := by
  simp only [goodD, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨ha, hb⟩, hd⟩, ca⟩, cb⟩ := h
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 1 < 40) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 2 < 40) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 549756338178, 549755289597, 0, 0), (0, 549758959618, 549752668157, 0, 0), (0, 824635031554, 137437511677, 0, 0), (0, 549756338178, 274877382653, 0, 0), (0, 549756338178, 274877120509, 0, 0), (0, 549757124610, 549754372092, 0, 0), (0, 549758959618, 549752668156, 0, 0), (0, 549756338178, 274876989437, 0, 0), (0, 549756338178, 137438035965, 0, 0), (0, 549756338178, 68718559229, 0, 0), (0, 549756338178, 68718493693, 0, 0), (0, 549756338178, 68718460925, 0, 0), (0, 549756338178, 34358722557, 0, 0), (0, 549756338178, 17178853373, 0, 0), (0, 549756338178, 17178836989, 0, 0), (0, 549756338178, 17178828797, 0, 0), (0, 549756338178, 8588894205, 0, 0), (0, 549756338178, 4293926909, 0, 0), (0, 549756338178, 4293922813, 0, 0), (0, 549756338178, 4293920765, 0, 0), (0, 549756338178, 2146437117, 0, 0), (0, 549756338178, 1072695293, 0, 0), (0, 549756338178, 1072694269, 0, 0), (0, 549756338178, 1072693757, 0, 0), (0, 549756338178, 535822845, 0, 0), (0, 549756338178, 267387389, 0, 0), (0, 549756338178, 267387133, 0, 0), (0, 549756338178, 267387005, 0, 0), (0, 549756338178, 133169277, 0, 0), (0, 549756338178, 66060413, 0, 0), (0, 549756338178, 66060349, 0, 0), (0, 549756338178, 66060317, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 549756338178, 32505885, 0, 0), (0, 549756338178, 15728669, 0, 0), (0, 549756338178, 15728653, 0, 0), (0, 549756338178, 15728645, 0, 0), (0, 549756338178, 7340037, 0, 0), (0, 3, 1099511627772, 0, 0), (0, 10, 1099511627765, 0, 0), (0, 34, 1099511627741, 0, 0), (0, 130, 1099511627645, 0, 0), (0, 514, 1099511627261, 0, 0), (0, 2050, 1099511625725, 0, 0), (0, 8194, 1099511619581, 0, 0), (0, 32770, 1099511595005, 0, 0), (0, 131074, 1099511496701, 0, 0), (0, 524290, 1099511103485, 0, 0), (0, 2097154, 1099509530621, 0, 0), (0, 274877906946, 824633720829, 0, 0), (0, 58, 1099511627717, 0, 0), (0, 226, 1099511627549, 0, 0), (0, 549753017602, 549756338429, 0, 0), (0, 898, 1099511626877, 0, 0), (0, 549753017346, 549756339197, 0, 0), (0, 549753017346, 549756338685, 0, 0), (0, 3586, 1099511624189, 0, 0), (0, 549753016322, 549756342269, 0, 0), (0, 549753016322, 549756340221, 0, 0), (0, 14338, 1099511613437, 0, 0), (0, 549753012226, 549756354557, 0, 0), (0, 549753012226, 549756346365, 0, 0), (0, 57346, 1099511570429, 0, 0), (0, 549752995842, 549756403709, 0, 0), (0, 549752995842, 549756370941, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 229378, 1099511398397, 0, 0), (0, 549752930306, 549756600317, 0, 0), (0, 549752930306, 549756469245, 0, 0), (0, 786434, 1099510841341, 0, 0), (0, 549754765314, 549756862461, 0, 0), (2, 1, 786434, 67, 68), (2, 16, 549756469245, 66, 69), (2, 17, 549756600317, 65, 70), (2, 1, 229378, 64, 71), (2, 14, 549756370941, 63, 72), (2, 15, 549756403709, 62, 73), (2, 1, 57346, 61, 74), (2, 12, 549756346365, 60, 75), (2, 13, 549756354557, 59, 76), (2, 1, 14338, 58, 77), (2, 10, 549756340221, 57, 78), (2, 11, 549756342269, 56, 79), (2, 1, 3586, 55, 80), (2, 8, 549756338685, 54, 81), (2, 9, 549756339197, 53, 82), (2, 1, 898, 52, 83), (2, 7, 549756338429, 51, 84), (2, 1, 226, 50, 85), (2, 1, 58, 49, 86), (2, 1, 274877906946, 48, 87), (2, 1, 2097154, 47, 88), (2, 1, 524290, 46, 89), (2, 1, 131074, 45, 90), (2, 1, 32770, 44, 91), (2, 1, 8194, 43, 92), (2, 1, 2050, 42, 93), (2, 1, 514, 41, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 1, 130, 40, 95), (2, 1, 34, 39, 96), (2, 1, 10, 38, 97), (2, 1, 3, 37, 98), (2, 22, 7340037, 36, 99), (2, 23, 15728645, 35, 100), (2, 3, 15728653, 34, 101), (2, 4, 15728669, 33, 102), (2, 24, 32505885, 32, 103), (2, 25, 66060317, 31, 104), (2, 5, 66060349, 30, 105), (2, 6, 66060413, 29, 106), (2, 26, 133169277, 28, 107), (2, 27, 267387005, 27, 108), (2, 7, 267387133, 26, 109), (2, 8, 267387389, 25, 110), (2, 28, 535822845, 24, 111), (2, 29, 1072693757, 23, 112), (2, 9, 1072694269, 22, 113), (2, 10, 1072695293, 21, 114), (2, 30, 2146437117, 20, 115), (2, 31, 4293920765, 19, 116), (2, 11, 4293922813, 18, 117), (2, 12, 4293926909, 17, 118), (2, 32, 8588894205, 16, 119), (2, 33, 17178828797, 15, 120), (2, 13, 17178836989, 14, 121), (2, 14, 17178853373, 13, 122), (2, 34, 34358722557, 12, 123), (2, 35, 68718460925, 11, 124), (2, 15, 68718493693, 10, 125), (2, 16, 68718559229, 9, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 36, 137438035965, 8, 127), (2, 37, 274876989437, 7, 128), (2, 19, 549752668156, 6, 129), (2, 19, 549754372092, 5, 130), (2, 17, 274877120509, 4, 131), (2, 18, 274877382653, 3, 132), (2, 0, 137437511677, 2, 133), (2, 0, 549752668157, 1, 134), (2, 38, 549755289597, 0, 135)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

def checkD : Nat → Nat → List Nat → Bool
  | 0, _, _ => false
  | f + 1, idx, d =>
    let (tag, a, b, c, e) := (nodes.getD (idx / 32) []).getD (idx % 32) (1, 0, 0, 0, 0)
    if tag == 0 then
      goodD d a b
    else if tag == 1 then
      decide (a < 40) && (d.getD a 0 == 0)
    else
      let cur := d.getD a 0
      let lo := cur &&& b
      checkD f c (d.set a lo) && checkD f e (d.set a (cur ^^^ lo))

private theorem inv_split {m : Graph} {d : List Nat} (hI : Inv m d)
    (hlen : d.length = 40) (x mask : Nat) :
    Inv m (d.set x ((d.getD x 0) &&& mask)) ∨
    Inv m (d.set x ((d.getD x 0) ^^^ ((d.getD x 0) &&& mask))) := by
  by_cases hx : x < 40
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
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (f idx : Nat) (d : List Nat) (hlen : d.length = 40) (hI : Inv m d)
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
    (List.range 40).all (fun x =>
      !decide ((base.getD x []).dedup.length < 3) ||
      (List.range 40).all (fun w =>
        decide (w = x ∨ w ∈ base.getD x []) || (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem dom0_base_ok :
    (List.range 40).all (fun x =>
      decide ((base.getD x []).dedup.length < 3) ||
      (base.getD x []).any (fun w => decide (w < 40) && (dom0.getD x 0).testBit w)) = true := by
  decide +kernel

private theorem inv0 {m : Graph}
    (sub : ∀ x < 40, ∀ w ∈ base.getD x [], w ∈ m x)
    (deg : ∀ x < 40, (∀ w ∈ m x, w < 40 ∧ w ≠ x) ∧ 3 ≤ (m x).toFinset.card) : Inv m dom0 := by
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
private theorem cert_dom : checkD 70 136 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 40, (∀ w ∈ m v, w < 40 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 40, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 70 136 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31100

theorem PEqualNP.Outside.L_lib_31100 : let N : List (List ℕ) := [[1, 20], [2, 39], [3, 22], [1, 4], [5, 24], [1, 6], [7, 26], [1, 8], [9, 28], [1, 10], [11, 30], [1, 12], [13, 32], [1, 14], [15, 34], [1, 16], [17, 36], [1, 18], [19, 38], [0, 1], [18, 21], [1, 22], [19, 23], [3, 24], [19, 25], [5, 26], [19, 27], [7, 28], [19, 29], [9, 30], [19, 31], [11, 32], [19, 33], [13, 34], [19, 35], [15, 36], [19, 37], [17, 38], [19, 39], [19, 20]]
∀ M : List (List ℕ), M.length = 40 →
  (∀ v : ℕ, v < 40 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 40 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 1 ∧ q 0 = 2 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31100.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
