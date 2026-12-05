import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_160447_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.or, [0, 4]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [2, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_160447_aux

theorem PEqualNP.Outside.L_meta_160447 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445894120903864560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_160447_aux.witness, PEqualNP.Outside.L_meta_160447_aux.basis, by decide, ?_⟩
  decide +kernel
