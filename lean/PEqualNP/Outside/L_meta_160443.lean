import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160443_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [0, 1]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.and, [5, 2]⟩,
    ⟨.not, [9]⟩,
    ⟨.and, [6, 8]⟩,
    ⟨.or, [10, 11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160443_aux

theorem PEqualNP.Outside.L_meta_160443 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17271286635182424063 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160443_aux.witness, PEqualNP.Outside.L_meta_160443_aux.basis, by decide, ?_⟩
  decide +kernel
