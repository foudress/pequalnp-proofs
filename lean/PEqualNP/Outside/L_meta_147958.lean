import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_147958_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.or, [5, 0]⟩,
    ⟨.not, [0]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_147958_aux

theorem PEqualNP.Outside.L_meta_147958 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17678305661760368640 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_147958_aux.witness, PEqualNP.Outside.L_meta_147958_aux.basis, by decide, ?_⟩
  decide +kernel
