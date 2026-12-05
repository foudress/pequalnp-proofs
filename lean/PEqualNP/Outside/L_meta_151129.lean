import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151129_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 1]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151129_aux

theorem PEqualNP.Outside.L_meta_151129 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18392683290277441536 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_151129_aux.witness, PEqualNP.Outside.L_meta_151129_aux.basis, by decide, ?_⟩
  decide +kernel
