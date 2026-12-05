import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_165188_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [5, 1]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [9, 6]⟩,
    ⟨.or, [8, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_165188_aux

theorem PEqualNP.Outside.L_meta_165188 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361658015954042858 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_165188_aux.witness, PEqualNP.Outside.L_meta_165188_aux.basis, by decide, ?_⟩
  decide +kernel
