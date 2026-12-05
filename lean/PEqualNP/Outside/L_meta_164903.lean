import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_164903_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [8, 3]⟩,
    ⟨.and, [2, 9]⟩,
    ⟨.or, [10, 7]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_164903_aux

theorem PEqualNP.Outside.L_meta_164903 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17940354033382912000 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_164903_aux.witness, PEqualNP.Outside.L_meta_164903_aux.basis, by decide, ?_⟩
  decide +kernel
