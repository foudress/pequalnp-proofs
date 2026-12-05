import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143017_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [0, 3]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.and, [7, 5]⟩,
    ⟨.and, [4, 6]⟩,
    ⟨.or, [9, 8]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143017_aux

theorem PEqualNP.Outside.L_meta_143017 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446742977050050560 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6 := by
  refine ⟨PEqualNP.Outside.L_meta_143017_aux.witness, PEqualNP.Outside.L_meta_143017_aux.basis, by decide, ?_⟩
  decide +kernel
