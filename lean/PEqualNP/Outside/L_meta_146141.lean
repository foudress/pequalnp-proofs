import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146141_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.not, [8]⟩,
    ⟨.not, [1]⟩,
    ⟨.and, [9, 10]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146141_aux

theorem PEqualNP.Outside.L_meta_146141 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (217020518514242355 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146141_aux.witness, PEqualNP.Outside.L_meta_146141_aux.basis, by decide, ?_⟩
  decide +kernel
