import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_144099_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.and, [6, 1]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [8, 4]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_144099_aux

theorem PEqualNP.Outside.L_meta_144099 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446731931837002996 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_144099_aux.witness, PEqualNP.Outside.L_meta_144099_aux.basis, by decide, ?_⟩
  decide +kernel
