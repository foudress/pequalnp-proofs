import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151218_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [1, 0]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.and, [8, 7]⟩,
    ⟨.or, [6, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151218_aux

theorem PEqualNP.Outside.L_meta_151218 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (9838394639919939532 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151218_aux.witness, PEqualNP.Outside.L_meta_151218_aux.basis, by decide, ?_⟩
  decide +kernel
