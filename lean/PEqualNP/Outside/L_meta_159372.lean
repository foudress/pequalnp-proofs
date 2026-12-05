import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_159372_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [4, 3]⟩,
    ⟨.or, [6, 5]⟩,
    ⟨.and, [7, 0]⟩,
    ⟨.or, [8, 0]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.and, [10, 1]⟩,
    ⟨.and, [11, 2]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_159372_aux

theorem PEqualNP.Outside.L_meta_159372 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889313184906510464 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_159372_aux.witness, PEqualNP.Outside.L_meta_159372_aux.basis, by decide, ?_⟩
  decide +kernel
