import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_166464_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 5]⟩,
    ⟨.or, [0, 6]⟩,
    ⟨.and, [0, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_166464_aux

theorem PEqualNP.Outside.L_meta_166464 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12250071731268878165 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_166464_aux.witness, PEqualNP.Outside.L_meta_166464_aux.basis, by decide, ?_⟩
  decide +kernel
