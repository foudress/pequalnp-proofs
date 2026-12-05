import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_148385_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 3]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.and, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_148385_aux

theorem PEqualNP.Outside.L_meta_148385 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12153149036248991744 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_148385_aux.witness, PEqualNP.Outside.L_meta_148385_aux.basis, by decide, ?_⟩
  decide +kernel
