import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_155337_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 2]⟩,
    ⟨.or, [6, 4]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [9, 5]⟩,
    ⟨.and, [10, 2]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_155337_aux

theorem PEqualNP.Outside.L_meta_155337 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17361641408376602624 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_155337_aux.witness, PEqualNP.Outside.L_meta_155337_aux.basis, by decide, ?_⟩
  decide +kernel
