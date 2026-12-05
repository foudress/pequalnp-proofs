import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143514_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 5]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [6, 7]⟩,
    ⟨.and, [8, 1]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143514_aux

theorem PEqualNP.Outside.L_meta_143514 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14699974360282746060 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143514_aux.witness, PEqualNP.Outside.L_meta_143514_aux.basis, by decide, ?_⟩
  decide +kernel
