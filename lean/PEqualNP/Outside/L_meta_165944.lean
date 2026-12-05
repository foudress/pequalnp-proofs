import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165944_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [7, 4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [11, 2]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165944_aux

theorem PEqualNP.Outside.L_meta_165944 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18443349816637452528 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_165944_aux.witness, PEqualNP.Outside.L_meta_165944_aux.basis, by decide, ?_⟩
  decide +kernel
