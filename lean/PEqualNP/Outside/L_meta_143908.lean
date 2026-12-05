import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143908_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [1]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [7, 4]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.not, [9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143908_aux

theorem PEqualNP.Outside.L_meta_143908 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (72004813201592319 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_143908_aux.witness, PEqualNP.Outside.L_meta_143908_aux.basis, by decide, ?_⟩
  decide +kernel
