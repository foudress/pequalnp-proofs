import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_158556_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.and, [6, 3]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.and, [8, 5]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 2]⟩,
    ⟨.and, [11, 0]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_158556_aux

theorem PEqualNP.Outside.L_meta_158556 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (11721359834076588714 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_158556_aux.witness, PEqualNP.Outside.L_meta_158556_aux.basis, by decide, ?_⟩
  decide +kernel
