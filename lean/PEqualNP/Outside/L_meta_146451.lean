import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146451_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146451_aux

theorem PEqualNP.Outside.L_meta_146451 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073494855679 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146451_aux.witness, PEqualNP.Outside.L_meta_146451_aux.basis, by decide, ?_⟩
  decide +kernel
