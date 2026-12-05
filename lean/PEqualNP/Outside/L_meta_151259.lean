import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_151259_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 5]⟩,
    ⟨.or, [2, 3]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 8]⟩,
    ⟨.or, [0, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_151259_aux

theorem PEqualNP.Outside.L_meta_151259 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (12658122851652141050 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_151259_aux.witness, PEqualNP.Outside.L_meta_151259_aux.basis, by decide, ?_⟩
  decide +kernel
