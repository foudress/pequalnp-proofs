import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_142446_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [1, 3]⟩,
    ⟨.not, [4]⟩,
    ⟨.or, [7, 2]⟩,
    ⟨.or, [6, 8]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_142446_aux

theorem PEqualNP.Outside.L_meta_142446 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18445899648779223039 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_142446_aux.witness, PEqualNP.Outside.L_meta_142446_aux.basis, by decide, ?_⟩
  decide +kernel
