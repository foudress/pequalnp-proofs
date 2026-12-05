import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159189_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [3]⟩,
    ⟨.and, [3, 1]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [5, 8]⟩,
    ⟨.and, [4, 0]⟩,
    ⟨.or, [10, 6]⟩,
    ⟨.or, [11, 9]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159189_aux

theorem PEqualNP.Outside.L_meta_159189 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12321717737175843071 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159189_aux.witness, PEqualNP.Outside.L_meta_159189_aux.basis, by decide, ?_⟩
  decide +kernel
