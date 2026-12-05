import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143387_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [3, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [7]⟩,
    ⟨.or, [8, 6]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143387_aux

theorem PEqualNP.Outside.L_meta_143387 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446743051507334929 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_143387_aux.witness, PEqualNP.Outside.L_meta_143387_aux.basis, by decide, ?_⟩
  decide +kernel
