import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143775_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 3]⟩,
    ⟨.or, [1, 4]⟩,
    ⟨.and, [6, 2]⟩,
    ⟨.or, [0, 7]⟩,
    ⟨.or, [8, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143775_aux

theorem PEqualNP.Outside.L_meta_143775 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742969902956270 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143775_aux.witness, PEqualNP.Outside.L_meta_143775_aux.basis, by decide, ?_⟩
  decide +kernel
