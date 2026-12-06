import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_31292

abbrev Graph := Nat → List Nat

def base : List (List Nat) :=
  [[1, 3], [2, 13], [0, 28], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [1, 2], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [0, 2], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [0, 1]]

def dom0 : List Nat := [274877906932, 274877898745, 274609471482, 274877906917, 274877906891, 274877906845, 274877906747, 274877906557, 274877906171, 274877905405, 274877903867, 274877900797, 274877902841, 274877882363, 274877857790, 274877808635, 274877710334, 274877513723, 274877120510, 274876334075, 274874761214, 274871615483, 274865324030, 274852741115, 274827575294, 274777243643, 274676580350, 274743689210, 274072600574, 273267294205, 271656681470, 268435455997, 261993005054, 249108103165, 223338299390, 171798691837, 68719476734, 137438953468]

def Apart (m : Graph) : Prop :=
  ∃ p q : Nat → Nat, p 0 = 20 ∧ q 0 = 27 ∧
    (∀ i, p (i + 1) ∈ m (p i) ∧ q (i + 1) ∈ m (q i)) ∧ ∀ i j, p i ≠ q j

def Inv (m : Graph) (d : List Nat) : Prop :=
  ∀ x < 38, ∃ w < 38, (d.getD x 0).testBit w = true ∧ w ∈ m x

def gok (d : List Nat) (s : Nat) (x : Nat) : Bool :=
  ((base.getD x []).any fun w => decide (w < 38) && s.testBit w) ||
    (((d.getD x 0) &&& s) == (d.getD x 0))

def closedD (d : List Nat) (s : Nat) : Bool :=
  (List.range 38).all fun x => !s.testBit x || gok d s x

def goodD (d : List Nat) (a b : Nat) : Bool :=
  a.testBit 20 && b.testBit 27 && ((a &&& b) == 0) && closedD d a && closedD d b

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
  obtain ⟨p, hp, ep, sp⟩ := walkD sub hI ca (by decide : 20 < 38) ha
  obtain ⟨q, hq, eq, sq⟩ := walkD sub hI cb (by decide : 27 < 38) hb
  refine ⟨p, q, hp, hq, fun i => ⟨ep i, eq i⟩, ?_⟩
  intro i j hij
  have hbit : (a &&& b).testBit (p i) = true := by
    rw [Nat.testBit_and, (sp i).2, hij, (sq j).2]; rfl
  rw [hd] at hbit
  simp at hbit

private def nd_0 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 1073155, 274876833788, 0, 0), (0, 274613141508, 264765435, 0, 0), (0, 1073155, 137437880316, 0, 0), (0, 137174188036, 137703718907, 0, 0), (0, 1073155, 68718403580, 0, 0), (0, 68454711300, 206423195643, 0, 0), (0, 1073155, 34358665212, 0, 0), (0, 34094972932, 240782934011, 0, 0), (0, 1073155, 17178796028, 0, 0), (0, 16915103748, 257962803195, 0, 0), (0, 1073155, 8588861436, 0, 0), (0, 8325169156, 266552737787, 0, 0), (0, 1073155, 4293894140, 0, 0), (0, 4030201860, 270847705083, 0, 0), (0, 1073155, 2146410492, 0, 0), (0, 1882718212, 272995188731, 0, 0), (0, 1073155, 1072668668, 0, 0), (0, 808976388, 274068930555, 0, 0), (0, 1073155, 535797756, 0, 0), (0, 272105476, 274605801467, 0, 0), (0, 1073155, 267362300, 0, 0), (0, 3670020, 274874236923, 0, 0), (0, 1056761, 274876850182, 0, 0), (0, 1073145, 274876833798, 0, 0), (0, 1122297, 274876784646, 0, 0), (0, 1318905, 274876588038, 0, 0), (0, 1843193, 274876063750, 0, 0), (0, 5251065, 274872655878, 0, 0), (0, 17833977, 274860072966, 0, 0), (0, 68165625, 274809741318, 0, 0), (0, 269492217, 274608414726, 0, 0), (0, 1074798585, 273803108358, 0, 0)]
private def nd_1 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 4296024057, 270581882886, 0, 0), (0, 17180925945, 257696980998, 0, 0), (0, 68720533497, 206157373446, 0, 0), (0, 137440010233, 137437896710, 0, 0), (0, 1081337, 274876825606, 0, 0), (0, 1171449, 274876735494, 0, 0), (0, 1515513, 274876391430, 0, 0), (0, 7348217, 274870558726, 0, 0), (0, 30416889, 274847490054, 0, 0), (0, 118497273, 274759409670, 0, 0), (0, 7517249529, 267360657414, 0, 0), (0, 30065827833, 244812079110, 0, 0), (0, 257699119097, 17178787846, 0, 0), (0, 808452102, 274068930553, 0, 0), (0, 1611669497, 273266237446, 0, 0), (0, 1611669497, 272997801990, 0, 0), (0, 273268375545, 1609531398, 0, 0), (0, 537927673, 274339979270, 0, 0), (0, 537944057, 274339962886, 0, 0), (0, 4832894969, 270045011974, 0, 0), (0, 17717796857, 257160110086, 0, 0), (0, 69257404409, 205620502534, 0, 0), (0, 137976881145, 136901025798, 0, 0), (0, 537952249, 274339954694, 0, 0), (0, 30602698745, 244275208198, 0, 0), (0, 258235990009, 16641916934, 0, 0), (0, 6980378617, 267897528326, 0, 0), (0, 268973408249, 5904498694, 0, 0), (0, 2685411321, 272192495622, 0, 0), (0, 2685427705, 272192479238, 0, 0), (0, 19865280505, 255012626438, 0, 0), (0, 71404888057, 203473018886, 0, 0)]
private def nd_2 : List (Nat × Nat × Nat × Nat × Nat) := [(0, 140124364793, 134753542150, 0, 0), (0, 2685435897, 272192471046, 0, 0), (0, 260383473657, 14494433286, 0, 0), (0, 28455215097, 246422691846, 0, 0), (0, 251793539065, 23084367878, 0, 0), (0, 11275345913, 263602561030, 0, 0), (0, 11275362297, 263602544646, 0, 0), (0, 79994822649, 194883084294, 0, 0), (0, 148714299385, 126163607558, 0, 0), (0, 11275370489, 263602536454, 0, 0), (0, 114354561017, 160523345926, 0, 0), (0, 183074062329, 91803844614, 0, 0), (0, 45635084281, 229242822662, 0, 0), (0, 45635100665, 229242806278, 0, 0), (0, 183074037753, 91803869190, 0, 0), (0, 45635108857, 229242798086, 0, 0), (2, 35, 183074037753, 78, 79), (2, 35, 45635100665, 77, 80), (2, 35, 45635084281, 76, 81), (2, 36, 91803844614, 75, 82), (2, 34, 160523345926, 74, 83), (2, 33, 11275370489, 73, 84), (2, 33, 148714299385, 72, 85), (2, 33, 79994822649, 71, 86), (2, 33, 11275362297, 70, 87), (2, 33, 11275345913, 69, 88), (2, 34, 23084367878, 68, 89), (2, 32, 246422691846, 67, 90), (2, 31, 260383473657, 66, 91), (2, 31, 2685435897, 65, 92), (2, 31, 140124364793, 64, 93), (2, 31, 71404888057, 63, 94)]
private def nd_3 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 31, 19865280505, 62, 95), (2, 31, 2685427705, 61, 96), (2, 31, 2685411321, 60, 97), (2, 32, 5904498694, 59, 98), (2, 30, 267897528326, 58, 99), (2, 29, 258235990009, 57, 100), (2, 29, 30602698745, 56, 101), (2, 29, 537952249, 55, 102), (2, 29, 137976881145, 54, 103), (2, 29, 69257404409, 53, 104), (2, 29, 17717796857, 52, 105), (2, 29, 4832894969, 51, 106), (2, 29, 537944057, 50, 107), (2, 29, 537927673, 49, 108), (2, 30, 1609531398, 48, 109), (2, 2, 272997801990, 47, 110), (2, 28, 273266237446, 46, 111), (2, 12, 274068930553, 45, 112), (2, 12, 257699119097, 44, 113), (2, 12, 30065827833, 43, 114), (2, 12, 7517249529, 42, 115), (2, 12, 118497273, 41, 116), (2, 12, 30416889, 40, 117), (2, 12, 7348217, 39, 118), (2, 12, 1515513, 38, 119), (2, 12, 1171449, 37, 120), (2, 12, 1081337, 36, 121), (2, 12, 137440010233, 35, 122), (2, 12, 68720533497, 34, 123), (2, 12, 17180925945, 33, 124), (2, 12, 4296024057, 32, 125), (2, 12, 1074798585, 31, 126)]
private def nd_4 : List (Nat × Nat × Nat × Nat × Nat) := [(2, 12, 269492217, 30, 127), (2, 12, 68165625, 29, 128), (2, 12, 17833977, 28, 129), (2, 12, 5251065, 27, 130), (2, 12, 1843193, 26, 131), (2, 12, 1318905, 25, 132), (2, 12, 1122297, 24, 133), (2, 12, 1073145, 23, 134), (2, 12, 1056761, 22, 135), (2, 2, 3670020, 21, 136), (2, 2, 267362300, 20, 137), (2, 28, 272105476, 19, 138), (2, 28, 535797756, 18, 139), (2, 29, 808976388, 17, 140), (2, 29, 1072668668, 16, 141), (2, 30, 1882718212, 15, 142), (2, 30, 2146410492, 14, 143), (2, 31, 4030201860, 13, 144), (2, 31, 4293894140, 12, 145), (2, 32, 8325169156, 11, 146), (2, 32, 8588861436, 10, 147), (2, 33, 16915103748, 9, 148), (2, 33, 17178796028, 8, 149), (2, 34, 34094972932, 7, 150), (2, 34, 34358665212, 6, 151), (2, 35, 68454711300, 5, 152), (2, 35, 68718403580, 4, 153), (2, 36, 137174188036, 3, 154), (2, 36, 137437880316, 2, 155), (2, 37, 274613141508, 1, 156), (2, 37, 274876833788, 0, 157)]
def nodes : List (List (Nat × Nat × Nat × Nat × Nat)) := [nd_0, nd_1, nd_2, nd_3, nd_4]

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
private theorem cert_dom : checkD 81 158 dom0 = true := by
  decide +kernel

private theorem root {m : Graph}
    (deg : ∀ v < 38, (∀ w ∈ m v, w < 38 ∧ w ≠ v) ∧ 3 ≤ (m v).toFinset.card)
    (sub : ∀ v < 38, ∀ w ∈ base.getD v [], w ∈ m v) : Apart m :=
  soundD sub 81 158 dom0 (by decide) (inv0 sub deg) cert_dom

end PEqualNP.Outside.L_lib_31292

theorem PEqualNP.Outside.L_lib_31292 : let N : List (List ℕ) := [[1, 3], [2, 13], [0, 28], [1, 4], [2, 5], [1, 6], [2, 7], [1, 8], [2, 9], [1, 10], [2, 11], [1, 12], [1, 2], [2, 14], [0, 15], [2, 16], [0, 17], [2, 18], [0, 19], [2, 20], [0, 21], [2, 22], [0, 23], [2, 24], [0, 25], [2, 26], [0, 27], [0, 2], [0, 29], [1, 30], [0, 31], [1, 32], [0, 33], [1, 34], [0, 35], [1, 36], [0, 37], [0, 1]]
∀ M : List (List ℕ), M.length = 38 →
  (∀ v : ℕ, v < 38 → (∀ w ∈ N.getD v [], w ∈ M.getD v []) ∧ (∀ w ∈ M.getD v [], w < 38 ∧ w ≠ v) ∧ 3 ≤ (M.getD v []).toFinset.card) →
  ∃ p q : ℕ → ℕ, p 0 = 20 ∧ q 0 = 27 ∧
    (∀ i : ℕ, (p (i + 1) ∈ M.getD (p i) [] ∧ q (i + 1) ∈ M.getD (q i) [])) ∧
    (∀ i j : ℕ, p i ≠ q j) := by
  intro N M _ h
  exact PEqualNP.Outside.L_lib_31292.root (fun v hv => (h v hv).2) (fun v hv => (h v hv).1)
