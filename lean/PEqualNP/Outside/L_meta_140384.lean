import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_140384_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 5]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 0]⟩,
    ⟨.and, [8, 3]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [1, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_140384_aux

theorem PEqualNP.Outside.L_meta_140384 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14771750701826559487 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_140384_aux.witness, PEqualNP.Outside.L_meta_140384_aux.basis, by decide, ?_⟩
  decide +kernel
