import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_170453_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [4, 1]⟩,
    ⟨.not, [6]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.and, [4, 1]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [2, 10]⟩,
    ⟨.and, [11, 3]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_170453_aux

theorem PEqualNP.Outside.L_meta_170453 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16141094582300487680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_170453_aux.witness, PEqualNP.Outside.L_meta_170453_aux.basis, by decide, ?_⟩
  decide +kernel
