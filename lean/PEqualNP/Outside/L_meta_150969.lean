import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_150969_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 2]⟩,
    ⟨.or, [6, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.and, [1, 8]⟩,
    ⟨.and, [9, 3]⟩,
    ⟨.or, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_150969_aux

theorem PEqualNP.Outside.L_meta_150969 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18226080890351520768 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 8 := by
  refine ⟨PEqualNP.Outside.L_meta_150969_aux.witness, PEqualNP.Outside.L_meta_150969_aux.basis, by decide, ?_⟩
  decide +kernel
