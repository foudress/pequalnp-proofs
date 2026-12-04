import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_146245_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 4]⟩,
    ⟨.or, [1, 6]⟩,
    ⟨.and, [0, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_146245_aux

theorem PEqualNP.Outside.L_meta_146245 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6293630361553338367 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_146245_aux.witness, PEqualNP.Outside.L_meta_146245_aux.basis, by decide, ?_⟩
  decide +kernel
