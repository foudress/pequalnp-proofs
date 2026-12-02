import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7130

private def point (x : Fin 64) (i : Fin 6) : Bool := x.val.testBit i.val
private def code (x : Fin 6 → Bool) : Nat := ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0
private theorem code_point : ∀ a : Fin 64, code (point a) = a.val := by decide +kernel

private def hits (c : Fin 6 → Fin 3) (x : Fin 64) : Prop :=
  ∀ i, c i = 2 ∨ c i = if point x i then 1 else 0

private def separates (table : Nat) (a b z : Fin 64) : Bool :=
  !table.testBit z.val && ((z.val ^^^ a.val) &&& (z.val ^^^ b.val) == 0)

private theorem hits_between {c : Fin 6 → Fin 3} {a b z : Fin 64}
    (ha : hits c a) (hb : hits c b) (hz : (z.val ^^^ a.val) &&& (z.val ^^^ b.val) = 0) : hits c z := by
  intro i
  have hbit := congrArg (fun n : Nat => n.testBit i.val) hz
  simp only [Nat.testBit_and, Nat.testBit_xor, Nat.zero_testBit] at hbit
  have hd : point z i = point a i ∨ point z i = point b i := by
    change ((point z i ^^ point a i) && (point z i ^^ point b i)) = false at hbit
    cases hza : point z i <;> cases haa : point a i <;> cases hba : point b i <;>
      simp_all
  rcases hd with hd | hd
  · rw [hd]; exact ha i
  · rw [hd]; exact hb i

private theorem lower {table limit : Nat} {points : Array (Fin 64)} {exits : Array (Array (Fin 64))}
    (hl : limit < points.size)
    (hcheck : ∀ a b : Fin points.size,
      table.testBit points[a].val = true ∧
      (a = b ∨ separates table points[a] points[b] ((exits[a.val]?.getD #[])[b.val]?.getD 0) = true)) :
    ¬ (∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ limit ∧ ∀ x : Fin 6 → Bool,
      table.testBit (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6,
        cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0)) := by
  classical
  rintro ⟨cover, hcard, hcover⟩
  have observe (a : Fin points.size) : ∃ c ∈ cover, hits c points[a] := by
    apply (hcover (point points[a])).mp
    rw [code_point]
    exact (hcheck a a).1
  let select (a : Fin points.size) : Fin 6 → Fin 3 := Classical.choose (observe a)
  have selected (a : Fin points.size) : select a ∈ cover ∧ hits (select a) points[a] :=
    Classical.choose_spec (observe a)
  have inj : Set.InjOn select (↑(Finset.univ : Finset (Fin points.size)) : Set (Fin points.size)) := by
    intro a _ b _ he
    rcases (hcheck a b).2 with hab | hz
    · exact hab
    · exfalso
      let z := (exits[a.val]?.getD #[])[b.val]?.getD 0
      change separates table points[a] points[b] z = true at hz
      simp only [separates, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hz
      have hb' := (selected b).2
      rw [← he] at hb'
      have hz' := (hcover (point z)).mpr
        ⟨select a, (selected a).1, hits_between (selected a).2 hb' hz.2⟩
      rw [code_point, hz.1] at hz'
      contradiction
  have hc : points.size ≤ cover.card := by
    simpa using Finset.card_le_card_of_injOn select (fun a _ => (selected a).1) inj
  exact (not_lt_of_ge (hc.trans hcard)) hl

end PEqualNP.Outside.L_lib_7130

theorem PEqualNP.Outside.L_lib_7130 : ¬ (let code : (Fin 6 → Bool) → Nat := fun x => ∑ i : Fin 6, if x i then 2 ^ (i : Nat) else 0; ∃ cover : Finset (Fin 6 → Fin 3), cover.card ≤ 14 ∧ ∀ x : Fin 6 → Bool, (Nat.testBit ((2654823478 : Nat) + (3679251775 : Nat) * 4294967296) (code x) = true ↔ ∃ cube ∈ cover, ∀ i : Fin 6, cube i = (2 : Fin 3) ∨ cube i = (if x i then 1 else 0))) := by
  exact PEqualNP.Outside.L_lib_7130.lower (table := 15802266050029773878) (points := #[1, 2, 13, 14, 16, 19, 21, 25, 28, 31, 35, 36, 40, 47, 54])
    (exits := #[#[0, 0, 9, 0, 0, 3, 17, 9, 0, 3, 3, 0, 0, 3, 0],
      #[0, 0, 0, 6, 0, 3, 0, 0, 0, 3, 3, 0, 0, 3, 6],
      #[9, 0, 0, 12, 0, 3, 29, 9, 12, 15, 3, 12, 8, 15, 6],
      #[0, 6, 12, 0, 0, 3, 6, 8, 12, 15, 3, 6, 8, 15, 6],
      #[0, 0, 0, 0, 0, 17, 17, 17, 24, 17, 0, 0, 0, 0, 22],
      #[3, 3, 3, 3, 17, 0, 17, 17, 17, 23, 3, 0, 0, 3, 22],
      #[17, 0, 29, 6, 17, 17, 0, 17, 29, 23, 3, 52, 0, 7, 22],
      #[9, 0, 9, 8, 17, 17, 17, 0, 24, 29, 3, 0, 8, 9, 17],
      #[0, 0, 12, 12, 24, 17, 29, 24, 0, 29, 0, 12, 8, 12, 22],
      #[3, 3, 15, 15, 17, 23, 23, 29, 29, 0, 3, 6, 8, 15, 22],
      #[3, 3, 3, 3, 0, 3, 3, 3, 0, 3, 0, 38, 41, 39, 38],
      #[0, 0, 12, 6, 0, 0, 52, 0, 12, 6, 38, 0, 44, 38, 38],
      #[0, 0, 8, 8, 0, 0, 0, 8, 8, 8, 41, 44, 0, 41, 38],
      #[3, 3, 15, 15, 0, 3, 7, 9, 12, 15, 39, 38, 41, 0, 38],
      #[0, 6, 6, 6, 22, 22, 22, 17, 22, 22, 38, 38, 38, 38, 0]])
    (by decide) (by decide +kernel)
