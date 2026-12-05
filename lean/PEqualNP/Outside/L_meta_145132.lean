import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_145132_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.and, [4, 5]⟩,
    ⟨.and, [7, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.or, [9, 2]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_145132_aux

theorem PEqualNP.Outside.L_meta_145132 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17433997107504611327 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_145132_aux.witness, PEqualNP.Outside.L_meta_145132_aux.basis, by decide, ?_⟩
  decide +kernel
