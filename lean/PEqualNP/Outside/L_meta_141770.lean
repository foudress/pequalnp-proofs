import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_141770_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.not, [6]⟩,
    ⟨.and, [7, 1]⟩,
    ⟨.or, [8, 5]⟩], 9⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_141770_aux

theorem PEqualNP.Outside.L_meta_141770 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744069481956356 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 4 := by
  refine ⟨PEqualNP.Outside.L_meta_141770_aux.witness, PEqualNP.Outside.L_meta_141770_aux.basis, by decide, ?_⟩
  decide +kernel
