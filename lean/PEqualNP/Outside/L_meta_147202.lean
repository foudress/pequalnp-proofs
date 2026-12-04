import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147202_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [2]⟩,
    ⟨.and, [6, 6]⟩,
    ⟨.not, [5]⟩,
    ⟨.and, [4, 3]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [7, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147202_aux

theorem PEqualNP.Outside.L_meta_147202 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1080863910821564175 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_147202_aux.witness, PEqualNP.Outside.L_meta_147202_aux.basis, by decide, ?_⟩
  decide +kernel
