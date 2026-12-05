import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141941_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [3, 7]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.not, [8]⟩,
    ⟨.and, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141941_aux

theorem PEqualNP.Outside.L_meta_141941 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (71865158028229370 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_141941_aux.witness, PEqualNP.Outside.L_meta_141941_aux.basis, by decide, ?_⟩
  decide +kernel
