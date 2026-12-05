import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143484_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [2, 5]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [10, 6]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143484_aux

theorem PEqualNP.Outside.L_meta_143484 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (365156435285 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_143484_aux.witness, PEqualNP.Outside.L_meta_143484_aux.basis, by decide, ?_⟩
  decide +kernel
