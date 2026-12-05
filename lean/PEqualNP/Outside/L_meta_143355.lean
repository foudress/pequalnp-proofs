import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143355_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [3, 7]⟩,
    ⟨.and, [8, 0]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143355_aux

theorem PEqualNP.Outside.L_meta_143355 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6158484986476320127 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143355_aux.witness, PEqualNP.Outside.L_meta_143355_aux.basis, by decide, ?_⟩
  decide +kernel
