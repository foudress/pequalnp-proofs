import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146736_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 4]⟩,
    ⟨.or, [6, 6]⟩,
    ⟨.not, [3]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.not, [10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146736_aux

theorem PEqualNP.Outside.L_meta_146736 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16505559322371 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146736_aux.witness, PEqualNP.Outside.L_meta_146736_aux.basis, by decide, ?_⟩
  decide +kernel
