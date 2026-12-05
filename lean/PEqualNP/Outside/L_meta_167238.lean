import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167238_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [2, 3]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [0, 1]⟩,
    ⟨.not, [0]⟩,
    ⟨.or, [8, 7]⟩,
    ⟨.and, [10, 9]⟩,
    ⟨.or, [11, 5]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167238_aux

theorem PEqualNP.Outside.L_meta_167238 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744070828344388 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167238_aux.witness, PEqualNP.Outside.L_meta_167238_aux.basis, by decide, ?_⟩
  decide +kernel
