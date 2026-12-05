import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146922_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.or, [4, 0]⟩,
    ⟨.and, [2, 6]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 8]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146922_aux

theorem PEqualNP.Outside.L_meta_146922 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17294086816965612885 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146922_aux.witness, PEqualNP.Outside.L_meta_146922_aux.basis, by decide, ?_⟩
  decide +kernel
