import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159181_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 0]⟩,
    ⟨.or, [6, 2]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [8, 1]⟩,
    ⟨.and, [9, 7]⟩,
    ⟨.and, [2, 3]⟩,
    ⟨.or, [11, 10]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159181_aux

theorem PEqualNP.Outside.L_meta_159181 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18215086633064660168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159181_aux.witness, PEqualNP.Outside.L_meta_159181_aux.basis, by decide, ?_⟩
  decide +kernel
