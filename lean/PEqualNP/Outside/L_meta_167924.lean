import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_167924_aux

open PEqualNP.CircuitLowerBounds

def witness : Circuit :=
  ⟨[
    ⟨.and, [3, 1]⟩,
    ⟨.and, [6, 0]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.not, [2]⟩,
    ⟨.or, [9, 8]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.or, [11, 7]⟩], 12⟩

theorem basis : PEqualNP.MetaComplexity.FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_167924_aux

theorem PEqualNP.Outside.L_meta_167924 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (14920293627557021696 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7 := by
  refine ⟨PEqualNP.Outside.L_meta_167924_aux.witness, PEqualNP.Outside.L_meta_167924_aux.basis, by decide, ?_⟩
  decide +kernel
