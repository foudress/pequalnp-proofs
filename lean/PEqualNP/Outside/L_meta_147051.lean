import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147051_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 9]⟩,
    ⟨.and, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147051_aux

theorem PEqualNP.Outside.L_meta_147051 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6148914689821708561 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147051_aux.witness, PEqualNP.Outside.L_meta_147051_aux.basis, by decide, ?_⟩
  decide +kernel
