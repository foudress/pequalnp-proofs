import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_143270_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.or, [5, 1]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [3, 2]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.and, [7, 9]⟩], 10⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_143270_aux

theorem PEqualNP.Outside.L_meta_143270 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446726485818458112 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 5 := by
  refine ⟨PEqualNP.Outside.L_meta_143270_aux.witness, PEqualNP.Outside.L_meta_143270_aux.basis, by decide, ?_⟩
  decide +kernel
