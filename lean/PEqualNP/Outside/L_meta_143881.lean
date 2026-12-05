import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143881_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.not, [0]⟩,
    ⟨.or, [5, 6]⟩,
    ⟨.and, [5, 4]⟩,
    ⟨.or, [3, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143881_aux

theorem PEqualNP.Outside.L_meta_143881 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742975624008960 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143881_aux.witness, PEqualNP.Outside.L_meta_143881_aux.basis, by decide, ?_⟩
  decide +kernel
