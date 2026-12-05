import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142273_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 4]⟩,
    ⟨.and, [0, 2]⟩,
    ⟨.or, [6, 3]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [10, 9]⟩], 11⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142273_aux

theorem PEqualNP.Outside.L_meta_142273 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743936270598111 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_142273_aux.witness, PEqualNP.Outside.L_meta_142273_aux.basis, by decide, ?_⟩
  decide +kernel
