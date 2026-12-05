import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159332_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [6, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [0, 8]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.not, [11]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159332_aux

theorem PEqualNP.Outside.L_meta_159332 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72341263759770111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159332_aux.witness, PEqualNP.Outside.L_meta_159332_aux.basis, by decide, ?_⟩
  decide +kernel
